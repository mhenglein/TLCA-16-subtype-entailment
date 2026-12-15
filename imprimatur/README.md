# Checking the paper’s Lean references

The [Imprimatur workflow](../.github/workflows/imprimatur.yml) compares the
compiled Lean statements with [stored hashes](statements.tex). Each numbered
result in the [declaration map](../paper/lean-map.json) has one group, in map
order. Each group includes every mapped declaration, including definitions.
The initial baseline covers 30 results and 207 references to 205 declarations
at [b1a98ba](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/b1a98ba188558c817247b28d0a9aec3848be638a).
The paper build never reads this file.

[check.py](check.py) requires a label and both hashes for every group. It
checks that Lean locates each name in the file and at the line found by
[the paper checker](../paper/check.py). Imprimatur rejects changed statements,
changes to definitions it tracks, broken references and untrusted proofs.
A changed `sig` alone produces a warning. A proof rewrite can leave both
hashes unchanged.

This tests for changes since the [statement review](../paper/review.md).
It cannot tell whether the prose agrees with Lean or discharge the external
hypotheses in Section 12. Keep the [Lean checks](../lean/README.md) and review
the paper when the mathematics changes. See [Imprimatur’s trust checks](https://github.com/theorem-press/imprimatur/blob/6e77f81fceb3299a262d32faf12ceaba463ce6fb/docs/trust.md)
for the definitions it follows and the libraries it trusts.

## Run locally

Use Python 3.11 or newer and elan. From the repository root, build the pinned
tool once in a fresh directory. Its command line uses Lean 4.35.0. Its
extractor uses this project’s [Lean version](../lean/lean-toolchain).

```sh
git clone --no-checkout https://github.com/theorem-press/imprimatur.git tmp/imprimatur-src
git -C tmp/imprimatur-src checkout --detach 6e77f81fceb3299a262d32faf12ceaba463ce6fb
(cd tmp/imprimatur-src/splice && lake build imprimatur)
export PATH="$PWD/tmp/imprimatur-src/splice/.lake/build/bin:$PATH"
export IMPRIMATUR_CACHE="$PWD/tmp/imprimatur-cache"
imprimatur toolchain install "$(cat lean/lean-toolchain)"
```

Keep both exports in the shell. Build Lean first because the external
extractor reads the compiled modules. CI runs the same checks on relevant
pull requests and pushes to `main`.

```sh
(cd lean && lake build)
python3 -B imprimatur/test_check.py
python3 -B imprimatur/check.py
```

## Review a change

1. Compare the paper, the map and the changed Lean statements. Include their
   hypotheses and definitions. Fix any accidental changes first.
2. For a new result, add a `% Theorem …` label and a single `\leancheck{…}`
   line with the fully qualified names in map order, separated by `, `.
3. After review, record the hashes for the affected group only. For example,
   for Theorem 12.3 run
   `(cd imprimatur && imprimatur accept --no-install Subtail.Section12.theorem_12_3)`.
   This updates every group that contains that key. Inspect the diff and
   rerun the checks. CI never accepts changes.
