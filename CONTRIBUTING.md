# Contributing

Thanks for your interest in BatteriesBLAS. This file collects the conventions the library follows.
When in doubt, copy what the code nearby already does.

## Building and testing

```sh
lake build --wfail   # the library, the tests and the benchmarks, with warnings as errors
lake test            # the `#guard` tests in `BatteriesBLASTest`
lake exe bench       # the benchmarks, when a change may affect speed
```

CI runs `lake build --wfail`, `lake test` and `python3 scripts/generate.py --check`. Pushes to a
pull request run them on Linux x86_64 only; the merge queue runs them on Linux (x86 and ARM), macOS
and Windows before anything reaches `main`. To test every platform earlier, add the `full-ci` label
(it applies from the next push) or run the CI Pipeline workflow on the branch from the Actions tab.
Add the `benchmark` label to a pull request to compare its speed with its base.

## Performance changes

The `benchmark` label times the pull request against its base in the same job, on x86 Linux, ARM
Linux and macOS, whose CPUs differ in caches and cores. A performance change is accepted when, in
those same-job comparisons, it is at least 10% faster on two CPU families and no row is more than
5% slower on any. `scripts/bench_compare.py` marks both. Numbers from different runs, or from one
machine only, are hints, not evidence: GitHub's runners vary, and tuning to one of them has cost
speed on the others. No change may alter the Reference BLAS order of operations.

## Generated files

The `Float32` routines, tests and benchmarks are generated from the `Float64` versions, and the
`ComplexFloat32` ones from the `ComplexFloat64` versions. Edit only the templates,
`BatteriesBLAS/Float64.lean`, `BatteriesBLAS/Float64/`, `BatteriesBLAS/ComplexFloat64.lean`,
`BatteriesBLAS/ComplexFloat64/`, the matching files under `BatteriesBLASTest/` and
`BatteriesBLASBench/Float64.lean`, then regenerate the single-precision files:

```sh
python3 scripts/generate.py           # regenerate
python3 scripts/generate.py --check   # check that nothing is out of date
```

Text that depends on the precision, such as the constants of `nrm2` and test tolerances, goes in
the `SPECIFIC` table of the script, which fails if such text is left over. `Float` becomes
`Float32`, two columns longer, so keep template lines that mention `Float` short enough for the
generated line to fit. Anything that doesn't name an element type, such as the `USize` index
lemmas, goes in `BatteriesBLAS/Internal.lean` instead. Routines that mix the two precisions, such
as `dsdot` and `sdsdot`, are hand-written in `BatteriesBLAS/Mixed.lean`, with their tests in
`BatteriesBLASTest/Mixed.lean`; don't put them under `BatteriesBLAS/Float32/` or
`BatteriesBLAS/ComplexFloat32/`, whose untemplated files the script removes.

## Files

- Every Lean, Python and C file starts with the copyright and license header (workflows,
  lakefiles and `.git*` files don't), and every Lean file is a `module`.
- Each library module has a `/-! # Title -/` docstring, with `/-! ## … -/` headers for its parts.
- Every public declaration has a docstring (`linter.missingDocs` is on). Use `--` comments to
  explain why the code is the way it is.
- Mark declarations `public` one at a time, and `@[expose]` only where other modules must unfold
  the body. `BatteriesBLAS.Internal` holds private lemmas that are not part of the API; the
  modules that need them use `import all BatteriesBLAS.Internal`.
- Keep lines to 100 columns, except for Markdown tables and URLs.

## Lean style

- `variable` only right after `namespace` or a named `section`.
- `fun x => …`, not `↦` or `λ`; `<|` and `|>`, not `$`.
- `theorem`, not `lemma`.
- In attribute lists, `simp` comes before `grind`, and `expose` comes last: `@[simp, grind =]`,
  `@[inline, expose]`.
- Name unused hypotheses with a leading underscore (`_h`).
- Don't prefix a lemma with the name of a foreign type inside the library's namespaces.

## Proofs

- Use `lia` and `grind`, not `omega`.
- `lia` and `grind` run out of memory on literal `2^64` moduli, so keep `USize.size` symbolic.
- Inside the body of an `inplace` loop, write `grind [-PUnit]`. Plain `grind` may case-split on
  the loop's `Unit` state, since core marks `PUnit` as `grind cases eager`. Its proof then mentions
  the state, and the loop lemmas stop matching.
- Lemma names follow core and scalar-arrays: `getElem_axpy`, `data_axpy`, `size_gemmCol`.

## Design

- Specifications are exact `Float` equalities, in the order of operations of the reference BLAS
  (Reference-LAPACK `master`), with its special cases. A faster kernel must keep that order and be
  proved equal to the specification; a change that would reorder the operations, such as partial
  sums in `dot`, is not taken.
- Kernels are written with scalar-arrays' `inplace … do` notation, whose loops carry at most eight
  variables. A program that doesn't `return` gives the new array. Nested `inplace` loops more
  than two deep recurse on the stack, so split them into separate functions.
- Kernels fall back to the specification when the array is too large for `USize` indices, so that
  the specifications need no size hypotheses.
- The library has no dependencies besides lean4-scalar-arrays, pinned to an exact release, and
  Batteries, required (but not imported) as a Batteries cell, and no C code of its own.
  `scripts/cblas_bench.c` is only a benchmark.
- The workflows follow the Batteries cell template: the toolchain of `main` follows Batteries
  `main`, and that of `nightly-testing` follows the `green` branch of
  leanprover/downstream-lean4.

## Naming

- Routines keep the names of the reference BLAS without the precision prefix: `axpy`, `gemv`,
  `trsm`. Variants with a transposed or right-hand argument add a suffix: `gemvT`, `trsmRight`.
- `foo?` returns an `Option`, and `foo!` may panic on bad input: `iamax?` is `none` for the empty
  vector and `iamax!` is `0`, while `iamax` takes a proof that the vector is nonempty.

## Commits and pull requests

- Pull requests are squash-merged. The title is the commit message, in the
  [Conventional Commits](https://www.conventionalcommits.org) style, in lower case:
  `feat: …`, `fix: …`, `perf: …`, `refactor: …`, `docs: …` or `chore: …`. Changes to CI and
  workflows are `chore:`.
- Don't rewrite a branch's history after pushing it; merge `main` into it instead.
- Releases are git tags `vX.Y.Z`; the lakefile has no version.
