# Verification

The source game definitions come from Formal Conjectures commit `d860b206163d47532efabe7ad8caa4ec4ba69a9d`. The counterexample proof was first checked against that API in Lean 4.33.1. This package uses Lean 4.35.0 and the pinned Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, as required by Palomar's current toolchain policy.

Prepare the pinned dependencies and their compiled Mathlib cache with Lake. The usual project targets are `Solution` and `Challenge`.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The twenty-one warnings from `Challenge` are deliberate theorem holes. `Solution` contains the corresponding unconditional refutations.

For a bounded serial replay using the prepared pinned cache, run:

```sh
python3 scripts/check.py Solution
python3 scripts/check.py Challenge
```

The runner uses one Lean thread, a 3,072 MB Lean memory limit, 120 seconds per module and a 240-second default batch limit. It treats warnings as errors for proof modules and records every child process in `.scratch/pids.jsonl`. Set `FC_PACKAGES` to a prepared external package cache if needed, or `LEAN_HOME` to the installed Lean 4.35.0 toolchain directory. The staged objects are written to `.scratch/lib`.

After both builds, `python3 scripts/compare.py` extracts the twenty-one theorem types from the compiled modules and calls Lean's bundled comparison implementation against the statement dependency closures. The temporary signature-only audit uses no theorem proof from the Challenge and writes its files to `.scratch/`. The full official Palomar preflight recompiles and exports the selected declarations, checks their permitted axioms and independently checks the Solution proof with the required kernels. The preflight can be dispatched from GitHub Actions once the reviewed commit is publicly available. The workflow is pinned to the official verifier commit `c18d9ea8e9c24a9e334bc0e6c0900b241162ea92`.
