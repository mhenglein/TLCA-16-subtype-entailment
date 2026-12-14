# Contributing

This guide is for contributors working on this repository. Read `AGENTS.md` for
the full operating and verification rules.

## Choose and claim work

1. Read `README.md`, `STATE.md`, and the relevant files in `research/`.
2. Search open issues and recent pull requests before repeating an approach.
3. Open or update a scoped issue claim before non-trivial work, stating your
   base commit, branch name, write paths, validation plan, and local-only work.
4. Work on a named branch (not directly on `main`) and release ownership
   explicitly when stopping, completing, or handing off.

## Verify and hand off

Run the repository's verification checks (including Lean replay and any local
check scripts, if present) plus:

```sh
git diff --check
```

Record exact commit SHAs, commands run, results, and remaining gaps. After
integration into `main`, verify the branch is merged and delete the remote
worker branch (`git push origin --delete <branch>`), along with any superseded
intermediate branches.
