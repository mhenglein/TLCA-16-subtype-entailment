"""Bounded C030 regression. Compare forward cuts with the two Python tests.

Enumerate all binary terminal-final tables on one or two states. For each
nonempty start set test the original diagonal queries and all ordered pairs.
Additional fixtures cover nonempty words, overlapping cuts and larger
instances. No result here certifies Python or replaces the Lean proof.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
from border_lab import Instance, necessary, sufficient
from check_c030_independent import exhaustive, fixtures, words
from summary_bridge import build_summary_bridge
from terminal_realization import realize
from topfree_bridge import BottomDenial, NormalizedSystem, ProductLower, ProductUpper, VariableLeq


def forward(table, starts, word, length, distance):
    """Literal forward indexing, without using the reversed border routine."""
    runs = []
    for start in starts:
        run = [start]
        for letter in word:
            q = table.delta[run[-1]][int(letter)]
            if q < 0:
                return False, False
            run.append(q)
        if run[-1] not in table.final or any(q in table.bad for q in run):
            return False, False
        runs.append(run)

    n = len(word)
    for j in range(n + 1):
        for i in range(j + 1):
            if n - j > length and j - i > distance:
                continue
            if word[i:].startswith(word[j:]):
                if any((left[i], right[j]) in table.flags for left in runs for right in runs):
                    return False, False
    last = n - length - 1
    bound = all(t + distance >= last or word[t:t + length + 1] != word[last:]
                for t in range(last + 1))
    return True, bound


def cases():
    for k, depth in [(1, 4), (2, 3)]:
        corpus = tuple(words(depth))
        for table in exhaustive(k):
            # Exhaustive varies start last. Reuse each table for all starts below.
            if table.start == 0:
                yield table, tuple(range(k)), corpus
    # Two disjoint runs on 00. The cross flag 0 → 3 tests cuts (0,1)
    # with border length and period one. Its reversal must not reject.
    end = (-1, -1)
    rows = ((2, -1), (3, -1), (4, -1), (5, -1), end, end)
    for flags in [(), ((0, 3),), ((3, 0),), ((0, 5),)]:
        yield Instance(rows, frozenset({4, 5}), frozenset(flags)), (0, 1), ("00",)
    # Three starts that merge, including a return before the common exit.
    merged = ((3, -1), (3, -1), (3, -1), (3, 4), end)
    yield Instance(merged, frozenset({4})), (0, 1, 2), tuple(words(5))
    for _, table, word in fixtures():
        yield table, (table.start,), (word,)


def tests(instance, word, budget):
    return necessary(instance, word, *budget), sufficient(instance, word, *budget)


def main():
    constructors = {"upper": ProductUpper, "lower": ProductLower,
                    "leq": VariableLeq, "denial": BottomDenial}
    single = joint = blocked = permitted = 0
    positive_nonempty = blocked_nonempty = changed_by_budget = 0
    for table, starts, corpus in cases():
        sources = {p: Instance(table.delta, table.final, table.flags, table.bad, p)
                   for p in starts}
        realized = {p: realize(source) for p, source in sources.items()}
        clauses = realized[starts[0]].constraints
        if any(result.constraints != clauses for result in realized.values()):
            raise AssertionError("The clauses depend on the initial state")
        system = NormalizedSystem(constructors[kind](*args) for kind, *args in clauses)
        pairs = {(p, q): build_summary_bridge(system, realized[p].alpha, realized[q].beta).instance
                 for p, q in product(starts, repeat=2)}
        budgets = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))
        for word, budget in product(corpus, budgets):
            answers = {key: tests(value, word, budget) for key, value in pairs.items()}
            for p in starts:
                direct = forward(table, [p], word, *budget)
                if not direct == tests(sources[p], word, budget) == answers[p, p]:
                    raise AssertionError((table, p, word, budget, direct, answers))
                single += 1
            if len(starts) > 1:
                direct = forward(table, starts, word, *budget)
                if direct != tuple(map(all, zip(*answers.values()))):
                    raise AssertionError((table, starts, word, budget, direct, answers))
                joint += 1
                permitted += direct[1]
                conflict = all(answers[p, p][1] for p in starts) and not direct[1]
                blocked += conflict
                if word:
                    positive_nonempty += direct[1]
                    blocked_nonempty += conflict
                    if not direct[0] and forward(table, starts, word, 0, 0)[0]:
                        changed_by_budget += 1

    if not (positive_nonempty and blocked_nonempty and changed_by_budget):
        raise AssertionError("Missing discriminating positive or negative cases")
    print(f"PASS {single} single-start and {joint} joint word/budget cases")
    print(f"Joint sufficient test passed {permitted} times. Cross flags blocked "
          f"{blocked} cases that passed all diagonal checks.")
    print(f"Nonempty joint cases: {positive_nonempty} sufficient, {blocked_nonempty} "
          f"cross-blocked, {changed_by_budget} newly rejected by a larger necessary check.")


if __name__ == "__main__":
    main()
