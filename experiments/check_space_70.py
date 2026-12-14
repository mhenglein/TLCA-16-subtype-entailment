"""E068. Small, deterministic falsification tests for the ordinary complexity proofs.

No negative result of a length-capped search is used to infer entailment.
Run without -O. The default prints the receipt. --check compares it byte for byte.
"""

import argparse
import itertools
import json
import math
from collections import Counter, defaultdict
from pathlib import Path
from random import Random

from border_lab import Instance, border_witness, witness, words
from summary_bridge import build_summary_bridge
from terminal_realization import realize, terminal_restriction
from topfree_bridge import (BottomDenial, NormalizedSystem, ProductLower,
                            ProductUpper, VariableLeq, canonical_countermodel)


SEED = 20261214
RECEIPT = Path(__file__).resolve().parents[1] / "results" / "space-70.json"


def follow(p, q):
    """Transformations as image tuples. Apply p first, then q."""
    return tuple(q[i] for i in p)


def action(table, word):
    result = tuple(range(len(next(iter(table.values())))))
    for a in word:
        result = follow(result, table[a])
    return result


def incoming(table, start, word):
    result = [None]
    for a in word:
        result.append((start, a))
        start = table[a][start]
    return result


def check_lift(table, start, old, new, cuts, stats):
    """Literal test on all pairs. The shortening code does not compute comparisons."""
    assert len(cuts) == len(new) + 1 and cuts[0] == 0 and cuts[-1] == len(old)
    assert all(i < j for i, j in zip(cuts, cuts[1:]))
    original = incoming(table, start, old)
    assert incoming(table, start, new) == [original[i] for i in cuts]
    for j, t in enumerate(cuts):
        for i, s in enumerate(cuts[:j + 1]):
            if new[i:i + len(new) - j] == new[j:]:
                assert old[s:s + len(old) - t] == old[t:], (old, new, cuts, i, j)
                stats["comparisons_lifted"] += 1
    stats["levels"] += 1


def edge_indices(edge, table):
    """Erase loops of prefix actions, reserving the last letter on this edge."""
    stack = [action(table, ())]
    keep = []
    for i, a in enumerate(edge[:-1]):
        after = follow(stack[-1], table[a])
        if after in stack:
            pos = stack.index(after)
            del keep[pos:]
            del stack[pos + 1:]
        else:
            keep.append(i)
            stack.append(after)
    return tuple(keep + [len(edge) - 1])


def trie_indices(blocks, table):
    contexts = defaultdict(set)
    for block in blocks:
        for i, a in enumerate(block):
            contexts[block[i+1:]].add(a)
    marked = {(), *blocks}
    marked.update(v for v, letters in contexts.items() if len(letters) > 1)
    assert len(marked) <= 2 * len(set(blocks))
    keep = {(): ()}
    for child in sorted(marked - {()}, key=len):
        size = next(j for j in range(1, len(child) + 1) if child[j:] in marked)
        keep[child] = edge_indices(child[:size], table) + tuple(
            size + i for i in keep[child[size:]])
    images = {tuple(x[i] for i in keep[x]) for x in blocks}
    assert len(images) == len(set(blocks))
    return keep


def shorten(word, table, stats):
    w, start = word, 0
    cores = tuple(range(len(w)))
    layers = []
    while any(c is not None for c in cores):
        mark = w[-1]
        ends = [i for i, a in enumerate(w) if a == mark]
        starts = [0] + [i + 1 for i in ends[:-1]]
        blocks = tuple(w[i:j] for i, j in zip(starts, ends))
        layers.append((table, start, w, mark, starts))
        cores = (None,) + tuple(cores[i] for i in ends[:-1])
        assert sum(c is None for c in cores) <= len(layers)
        higher = {}
        for x in set(blocks):
            f = action(table, x)
            higher[x] = follow(table[mark], f) + (f[start],)
        start, w, table = len(table[mark]), blocks, higher
    # Independently count borders of the suffixes of the input.
    rank = max(sum(word[i:i+b] == word[len(word)-b:]
                   for b in range(len(word)-i+1)) for i in range(len(word)+1))
    assert len(w) <= len(layers) < rank
    cuts = list(range(len(w)+1))
    while layers:
        table, start, old, mark, starts = layers.pop()
        keep = trie_indices(w, table)
        new, mapping = [], []
        for pos, x in enumerate(w):
            base = starts[cuts[pos+1]-1]
            mapping.append(base)
            for i in keep[x]:
                new.append(x[i])
                mapping.append(base+i+1)
            new.append(mark)
        mapping.append(len(old))
        w, cuts = tuple(new), mapping
        check_lift(table, start, old, w, cuts, stats)
    stats["inputs"] += 1
    stats["strict_shortenings"] += int(len(w) < len(word))


def check_hierarchy(rng):
    stats = Counter()
    for size in (1, 2):
        choices = list(itertools.product(range(size), repeat=size))
        for f, g in itertools.product(choices, repeat=2):
            for w in words("01", 8):
                shorten(tuple(w), {"0": f, "1": g}, stats)
    for _ in range(300):
        size = rng.randint(1, 4)
        table = {a: tuple(rng.randrange(size) for _ in range(size)) for a in "01"}
        w = tuple(rng.choices("01", k=rng.randint(9, 44)))
        shorten(w, table, stats)
    assert stats["strict_shortenings"] > 0
    return stats


def live_stems(inst, stats):
    """Check the last-mismatch search against literal witnesses and concrete runs."""
    n = len(inst.delta)
    safe = {q for q in range(n) if q not in inst.bad and (q, q) not in inst.flags}
    live = safe.copy()
    while True:
        keep = {q for q in live if live.intersection(inst.delta[q])}
        if live == keep:
            break
        live = keep
    reach = {inst.start: ""} if inst.start in safe else {}
    for _ in range(n):
        for q, x in list(reach.items()):
            for b, r in enumerate(inst.delta[q]):
                if r in safe:
                    reach.setdefault(r, x + str(b))
    for q in sorted(live & inst.final):
        # Requiring a blank column includes every state after the first
        # policy step following a final state.
        if any(t == q for s, t in inst.flags):
            continue
        c, state = "", q
        for d in range(1, n+1):
            bit = next(b for b, r in enumerate(inst.delta[state]) if r in live)
            c += str(bit)
            state = inst.delta[state][bit]
            if state != q:
                continue
            for m in range(n*d):
                matched = "".join(c[i % d] for i in range(-m, 0))
                for a in sorted(reach):
                    if a == inst.start:
                        prefix = ""
                    else:
                        b = 1 - int(c[(-m-1) % d])
                        pred = next((p for p in reach if inst.delta[p][b] == a), None)
                        if pred is None:
                            continue
                        prefix = reach[pred] + str(b)
                    run = [a]
                    for b in matched:
                        run.append(inst.delta[run[-1]][int(b)])
                        if run[-1] not in safe:
                            break
                    if run[-1] != q:
                        continue
                    rotations = matched + c
                    if any((run[i], run[j]) in inst.flags
                           and rotations[i:i+d] == rotations[j:j+d]
                           for j in range(m+1) for i in range(j+1)):
                        continue
                    v = prefix + matched
                    sample = v + (c * (len(v)//d + 2))[:len(v)+d]
                    assert len(sample) <= 2*n*n+3*n and witness(inst, sample)
                    assert inst.run(sample)[-1] in live
                    stats["certificates"] += 1
                    yield sample


def check_policy(rng):
    stats = Counter()
    for _ in range(220):
        n = rng.randint(2, 5)
        final = frozenset(rng.sample(range(n), rng.randint(1, n-1)))
        delta = tuple(tuple(rng.choice(sorted(final) + [-1] if q in final
                                       else list(range(-1, n))) for _ in range(2))
                      for q in range(n))
        blank = {r for q in final for r in delta[q]}
        flags = frozenset((p, q) for p in range(n) for q in range(n)
                          if q not in blank and rng.randrange(3) == 0)
        inst = Instance(delta, final, flags,
                        frozenset(q for q in range(n) if rng.randrange(8) == 0))
        certs = list(live_stems(inst, stats))
        # Independently: a concrete witness followed by n safe edges implies
        # a repeat. A bounded miss is deliberately not used as a negative.
        for w in words("01", 5):
            if witness(inst, w) and any(witness(inst, w + "".join(bits))
                                        for bits in itertools.product("01", repeat=n)):
                assert certs
                stats["bounded_positive_words"] += 1
        stats["instances"] += 1
    assert stats["bounded_positive_words"] > 0
    return stats


def check_stopping(rng):
    stats = Counter()
    constructors = {"leq": VariableLeq, "denial": BottomDenial,
                    "upper": ProductUpper, "lower": ProductLower}
    for case in range(72):
        n = rng.randint(3, 6)
        sink = n - 1
        targets = frozenset(rng.sample(range(1, sink), rng.randint(1, n-2)))
        delta = tuple((sink, sink) if q == sink or q in targets
                      else (rng.randrange(n), rng.randrange(n)) for q in range(n))
        flags = frozenset((p, q) for p in range(n) for q in range(n)
                          if p != q and rng.randrange(4) == 0)
        total = Instance(delta, targets, flags)
        pruned = Instance(tuple((-1, -1) if q in targets else delta[q]
                                for q in range(n)), targets, flags)
        compiled = realize(pruned)
        assert compiled.variables == 2*n+1
        assert len(compiled.constraints) == 1+2*n-len(targets)+len(flags)
        sys = NormalizedSystem(constructors[kind](*args)
                               for kind, *args in compiled.constraints)
        query = (sys, compiled.alpha, compiled.beta)
        summary = build_summary_bridge(*query).instance
        terminal = terminal_restriction(summary)
        stats["tables"] += 1
        for w in words("01", 5):
            cuts = total.run(w)
            hole = cuts[-1] in targets and not any(
                (cuts[i], cuts[j]) in flags and w[i:].startswith(w[j:])
                for j in range(len(w)+1) for i in range(j))
            assert hole == witness(pruned, w) == border_witness(pruned, w)
            assert hole == witness(summary, w) == witness(terminal, w)
            stats["words"] += 1
            stats["holes"] += int(hole)
            if hole:
                assert all(summary.run(w+b)[-1] in summary.bad for b in "01")
            if case < 6 and len(w) <= 3:
                result = canonical_countermodel(*query, w)
                assert result.status == ("YES" if hole else "REJECTED_PATH")
                stats["canonical_checks"] += 1
    # Negatives for dropping irreflexivity and the final cut respectively.
    assert not witness(Instance(((1, 1), (-1, -1)), {1}, {(0, 0)}), "0")
    assert not witness(Instance(((1, 1), (-1, -1)), {1}, {(0, 1)}), "0")
    assert stats["holes"] > 0
    return stats


def unary_system(rows, final):
    k = len(rows)
    x, y, z, bot = range(k, k+4)
    clauses = [BottomDenial(bot), VariableLeq(x, 0), ProductLower(x, bot, y)]
    clauses.extend(ProductUpper(q, r, z) for q in range(k) for r in rows[q])
    clauses.extend(ProductUpper(q, z, bot) for q in sorted(final))
    return NormalizedSystem(clauses), x, y


def check_unary():
    stats = Counter()
    for k in (1, 2):
        subsets = [frozenset(q for q in range(k) if mask >> q & 1)
                   for mask in range(2**k)]
        for rows in itertools.product(subsets, repeat=k):
            for final in subsets:
                query = unary_system(rows, final)
                summary = build_summary_bridge(*query).instance
                stats["automata"] += 1
                reachable = {0}
                for t in range(2**k + 1):
                    w = "0"*t + "1"
                    missing = reachable.isdisjoint(final)
                    assert missing == witness(summary, w)
                    result = canonical_countermodel(*query, w)
                    assert result.status == ("YES" if missing else "REJECTED_PATH")
                    assert not witness(summary, "0"*t)
                    stats["marker_checks"] += 1
                    stats["missing"] += int(missing)
                    reachable = {r for q in reachable for r in rows[q]}
    for parts in ((2,), (2, 3), (4, 3, 5), (2, 3, 5, 7)):
        rows, final = [set()], {0}
        for size in parts:
            base = len(rows)
            rows[0].add(base + 1)
            rows.extend({base + (i+1) % size} for i in range(size))
            final.update(range(base, base+size-1))
        summary = build_summary_bridge(*unary_system(rows, final)).instance
        length = math.lcm(*parts)
        for t in range(length):
            assert witness(summary, "0"*t + "1") == (t == length-1)
        stats["cycle_marker_checks"] += length
    return stats


def step(states, relation):
    return {q for p in states for q in relation[p]}


def compose(left, right):
    return [step(row, right) for row in left]


def compressed(rows, initial, danger, flags, stem, block, copies, rest, last):
    """Power the augmented Boolean relation and check each mismatch window."""
    n = len(rows[0])
    i, d = len(stem), len(block)
    end = i + copies*d + rest
    assert i+d < n <= end and 0 <= rest < d
    tables = [[row | ({n} if row & danger else set()) for row in table] + [{n}]
              for table in rows]
    states = initial | ({n} if initial & danger else set())
    for b in stem:
        states = step(states, tables[b])
    power = [{k} for k in range(n+1)]
    for b in block:
        power = compose(power, tables[b])
    while copies:
        if copies & 1:
            states = step(states, power)
        power = compose(power, power)
        copies //= 2
    for b in block[:rest] + (last,):
        states = step(states, tables[b])
    if n in states:
        return False

    def bit(t):
        assert 0 <= t <= end
        if t == end:
            return last
        return stem[t] if t < i else block[(t-i) % d]

    for p, q in flags:
        shift = q-p
        begin = max(q, i+shift)
        tests = itertools.chain(range(q, min(i+shift, end)),
                                range(begin, min(begin+d, end)), (end,))
        if all(bit(t) == bit(t-shift) for t in tests):
            return False
    return True


def check_periods(rng):
    stats = Counter()
    for case in range(1600):
        n = rng.randint(2, 9)
        i = rng.randrange(n-1)
        d = rng.randint(1, n-1-i)
        stem = tuple(rng.randrange(2) for _ in range(i))
        block = tuple(rng.randrange(2) for _ in range(d))
        end = rng.choice((n, n+1, rng.randint(n, n+80)))
        copies, rest = divmod(end-i, d)
        last = rng.randrange(2)
        w = stem + block*copies + block[:rest] + (last,)
        rows = [[{r for r in range(n) if rng.randrange(n) == 0}
                 for _ in range(n)] for _ in range(2)]
        initial = {0}
        danger = {rng.randrange(n)} if case % 3 else set()
        flags = {(p, q) for q in range(n) for p in range(q+1)
                 if rng.randrange(n+1) == 0}
        states = initial
        visited = set(initial)
        for b in w:
            states = step(states, rows[b])
            visited.update(states)
        literal = visited.isdisjoint(danger) and all(
            w[p:p+len(w)-q] != w[q:] for p, q in flags)
        assert literal == compressed(rows, initial, danger, flags, stem, block,
                                     copies, rest, last)
        stats["literal_checks"] += 1
        stats["accepted"] += int(literal)
        stats["earlier_danger_only"] += int(bool(visited & danger) and not states & danger)
    # A length with over a thousand bits. A final mismatch repairs periodic
    # agreement, but cannot repair an earlier visit to danger.
    rows = [[{1}, {2}, set()], [{0}, {1}, {2}]]
    for last, danger, answer in ((0, set(), False), (1, set(), True), (1, {1}, False)):
        assert compressed(rows, {0}, danger, {(0, 1)}, (), (0,), 2**1024, 0, last) == answer
        stats["large_checks"] += 1
    assert stats["earlier_danger_only"] > 0
    return stats


def check_packets():
    """Exhaustive comparison layer for pairs of small packets, apart from parsing."""
    alphabet = tuple(words("01", 2))
    packets = [(probes, master) for count in range(2)
               for probes in itertools.product(alphabet, repeat=count)
               for master in alphabet]
    packets.extend([(("0", "1"), "01"), (("01", "1"), "01"), (("", ""), "")])
    stats = Counter()
    for left, right in itertools.product(packets, repeat=2):
        body, colors = "", []
        for j, (probes, master) in enumerate((left, right)):
            for part, data, delim in (("P", "".join(x+"#" for x in probes), "!"),
                                      ("B", master, "#")):
                colors.extend((j, part, color) for color in "^" + data)
                body += data + delim
        assert len(colors) == len(body)
        valid = True
        for i, (a, src, old) in enumerate(colors):
            for j, (b, dst, new) in enumerate(colors[i+1:], i+1):
                if old == new:
                    continue
                compare = (a < b and src == dst) or (
                    a == b == 1 and src == "P" and old in "01" and dst == "B")
                if compare and body[i:].startswith(body[j:]):
                    valid = False
        assert valid == (left == right and all(right[1].endswith(x) for x in right[0]))
        stats["packet_pairs"] += 1
        stats["valid"] += int(valid)
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions required")
    result = {
        "seed_per_random_suite": SEED,
        "hierarchy": check_hierarchy(Random(SEED)),
        "live_policy": check_policy(Random(SEED)),
        "packet_comparisons": check_packets(),
        "stopping": check_stopping(Random(SEED)),
        "periodic_verifier": check_periods(Random(SEED)),
        "unary": check_unary(),
        "scope": "Finite checks only. No inference from bounded absence of witnesses.",
    }
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.check:
        if data.encode() != RECEIPT.read_bytes():
            raise SystemExit("E068 receipt mismatch")
        print("E068 PASS")
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
