# Run a query

[Explicit-top examples](../lean/Examples16.lean) use the Lean interface. For bottom and binary product, the JSON solver also supports countermodels and finite-tree queries.

From the repository root, run

```sh
(cd lean && lake build +Subtail.EntailmentPrepared +Subtail.FiniteTreeDecision +Subtail.RegularTreeCertificate)
python3 scripts/subtail.py examples/entailment/premise.json --timeout 20
python3 scripts/subtail.py examples/entailment/reverse.json --timeout 20
python3 scripts/subtail.py examples/finite-trees/forced-infinite.json --finite-trees
```

The [first query](entailment/premise.json) repeats a premise. The [reverse](entailment/reverse.json) has a countermodel. The [third input](finite-trees/forced-infinite.json) has no finite model, so every query follows in finite-tree mode.

Expressions are variable names, `"bottom"` or `{"prod":[left,right]}`. The solver returns `ENTAILED`, `NOT_ENTAILED` or `UNKNOWN` on a resource limit. Countermodel search can time out independently of the answer. Check a supplied graph or request a Lean certificate with

```sh
python3 scripts/subtail.py examples/entailment/zero-spine.json --check-model examples/entailment/zero-spine-model.json
python3 scripts/subtail.py examples/countermodels/alternating-spine.json --timeout 60 --verify-certificate
```

[Certificate theorem](../lean/Subtail/RegularTreeCertificate.lean) · [Extraction argument](../notes/2026-09-20-regular-countermodels.md). Python handles JSON and graph extraction.
