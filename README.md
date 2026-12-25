# BatteriesBLAS

[![CI](https://github.com/fgdorais/batteries-blas/actions/workflows/cd-pipeline.yml/badge.svg)](https://github.com/fgdorais/batteries-blas/actions/workflows/cd-pipeline.yml)

Basic Linear Algebra Subprograms written entirely in Lean 4, on the unboxed arrays of
[lean4-scalar-arrays](https://github.com/fgdorais/lean4-scalar-arrays), with no C code of its own,
as a [Batteries](https://github.com/leanprover-community/batteries) cell. The routines come with
proved specifications; their speed is measured, not promised.

It has, on `Float64` and `Float32`, the BLAS Level 1 routines on strided vectors, `gemv`, `ger`,
`symv`, `syr`, `syr2` and `trsv`, `trmv` (with their transposed forms), the band routines `gbmv`,
`sbmv`, `tbmv` and `tbsv` (with theirs), the packed routines `spmv`, `spr`, `spr2`, `tpmv` and
`tpsv` (with theirs), and `gemm`, `syrk`, `syr2k`, `trsm` and `trmm` (with theirs) and `symm` on
matrices with an offset and a leading dimension, as well as the mixed-precision `dsdot` and
`sdsdot`. The `Float32` routines are in the namespace `BLAS.Float32`, with the same names and
specifications as those of `BLAS.Float64`, on `Float32Array`.

On complex vectors, `BLAS.ComplexFloat64.Vec n` and `BLAS.ComplexFloat32.Vec n`, it has the Level 1
routines `axpy`, `scal`, `rscal` (`zdscal`), `copy`, `swap`, `dotu`, `dotc`, `asum`, `nrm2`,
`iamax`, `rot` (`zdrot`) and `rotg`, on elements of type `ComplexFloat` and `ComplexFloat32` from
[batteries-complex-float](https://github.com/fgdorais/batteries-complex-float). A complex vector
stores its elements interleaved in a `Float64Array` (or `Float32Array`), the real part of each
element followed by its imaginary part, as Fortran and C do; its offset and stride count elements.
Complex matrices, `BLAS.ComplexFloat64.Mat m n`, are stored the same way in column-major order, with
an offset and a leading dimension counted in elements. On them it has `gemv`, `gemvT` and `gemvC`
(`zgemv` with `TRANS = 'N'`, `'T'` and `'C'`), `geru` and `gerc`, and the Hermitian `hemv`, `her`
and `her2`, which read and update the upper triangle of `A` (`.upper`) or its lower triangle, and
the triangular `trmv`, `trmvT`, `trmvC`, `trsv`, `trsvT` and `trsvC` (`ztrmv` and `ztrsv`), with a
unit diagonal (`.unit`) or not. On band matrices, stored as in the reference BLAS, it has `gbmv`,
`gbmvT` and `gbmvC` (`zgbmv`), the Hermitian `hbmv` (`zhbmv`), and the triangular `tbmv`, `tbmvT`,
`tbmvC`, `tbsv`, `tbsvT` and `tbsvC` (`ztbmv` and `ztbsv`). On packed triangles, `ap : Vec (n * (n +
1) / 2)` as in the reference BLAS, it has the Hermitian `hpmv`, `hpr` and `hpr2` (`zhpmv`, `zhpr`
and `zhpr2`) and the triangular `tpmv`, `tpmvT`, `tpmvC`, `tpsv`, `tpsvT` and `tpsvC` (`ztpmv` and
`ztpsv`). On Level 3 it has `gemm` (`zgemm`) with each factor as it is, transposed or conjugated and
transposed: `gemm`, `gemmNT`, `gemmNC`, `gemmTN`, `gemmTT`, `gemmTC`, `gemmCN`, `gemmCT` and
`gemmCC`, where the first letter is for `A` and the second for `B`, and the Hermitian `hemm` and
`hemmRight` (`zhemm` with `SIDE = 'L'` and `'R'`), `herk` and `herkC` (`zherk` with `TRANS = 'N'`
and `'C'`), and `her2k` and `her2kC` (`zher2k`), and the complex symmetric `symm` and `symmRight`
(`zsymm`), `syrk` and `syrkT` (`zsyrk` with `TRANS = 'N'` and `'T'`), and `syr2k` and `syr2kT`
(`zsyr2k`), and the triangular `trmm`, `trmmT` and `trmmC`, and `trmmRight`, `trmmRightT` and
`trmmRightC` (`ztrmm` with `SIDE = 'L'` and `'R'`), and `trsm`, `trsmT`, `trsmC`, `trsmRight`,
`trsmRightT` and `trsmRightC` (`ztrsm`).

## Usage

```lean
import BatteriesBLAS

open BLAS.Float64

def x : Vec 3 := .ofList [1, 2, 3]
def y : Vec 3 := .ofList [4, 5, 6]

#eval (Vec.axpy 2 x y).toList  -- [6, 9, 12]
#eval Vec.dot x y              -- 32

example (α : Float) (hα : (α == 0) = false) (x y : Vec n) (i : Nat) (h : i < n) :
    (Vec.axpy α x y)[i] = α * x[i] + y[i] := by simp [hα]
```

`Vec n` is a vector of `n` floats, stored in a `Float64Array` with an offset `off` and a stride
`inc`, as in the reference BLAS: `x[i]` is at the index `off + inc * i`. The stride is positive,
unless `n ≤ 1`. `Vec.ofFn`, `Vec.ofList` and `Vec.ofArray` make contiguous vectors, and
`Vec.ofStride? a off inc` makes a strided view of the array `a`. Every routine has a specification
as an exact `Float` equality, in the order the routine evaluates. The routines follow the
semantics of the reference BLAS (Reference-LAPACK `master`), including its special cases, such as
`α = 0` in `axpy`, which returns `y` without reading `x`:

| Routine | Result | Specification |
|---|---|---|
| `axpy α x y` | `α * x + y`, over `y` | `if α == 0 then y[i] else α * x[i] + y[i]` |
| `axpby α x β y` | `α * x + β * y`, over `y` (not in the reference BLAS; as OpenBLAS's `daxpby`) | `axpbyAt α β x[i] y[i]` |
| `scal α x` | `α * x`, over `x` | `(scal α x)[i] = α * x[i]` |
| `copy x y` | `x`, over `y` | `(copy x y)[i] = x[i]` |
| `swap x y` | `(y, x)` | `swap_fst`, `swap_snd` |
| `rot c s x y` | `(c * x + s * y, c * y - s * x)`, over `x` and `y` | `getElem_rot_fst`, `getElem_rot_snd` |
| `rotm p x y` | `H * (x, y)` for the modified rotation `p`, over `x` and `y` | `getElem_rotm_fst`, `getElem_rotm_snd` |
| `dot x y` | `Σ x[i] * y[i]` | `Nat.fold n (fun i h s => s + x[i] * y[i]) 0` |
| `asum x` | `Σ \|x[i]\|` | `Nat.fold n (fun i h s => s + x[i].abs) 0` |
| `nrm2 x` | `√(Σ x[i] * x[i])`, scaled | `nrm2Finish (Nat.fold n (nrm2Step x) (0, 0, 0))` |
| `iamax! x` | index of the first largest `\|x[i]\|`, or first `NaN` | `(Nat.fold n (iamaxStep x) (0, 0)).1` |

The updates work in place when their output vector's array is not shared, and copy it once
otherwise. They leave the elements of the array outside the vector unchanged: `data_axpy` and the
other `data_` lemmas give the whole array as a scalar-arrays `modifyAt` of the old one, at the
indices `x.stride.idx i` of the vector. The loops are the same for every stride, and run as fast
at stride `1` as loops over contiguous indices.
`nrm2` is Blue's algorithm, as in the reference `dnrm2`: it sums the squares of the small, the
mid-range and the big elements in three accumulators, scaled by powers of `2`, so it overflows or
underflows only when the norm does. `iamax!` counts from `0`, unlike the reference BLAS, and is `0`
for the empty vector. `iamax x h` returns the same index as a `Fin n`, given `h : n ≠ 0`, and
`iamax? x` as an `Option (Fin n)`, which is `none` for the empty vector.

`rotg a b` and `rotmg d1 d2 x1 y1` construct a rotation and a modified rotation, step for step as
the reference `drotg` and `drotmg`, and return their results in the structures `Rotg` and `Rotmg`
rather than in their arguments. A `RotmParam` is the reference `DPARAM`: its flag says which
entries of `H` `rotm` reads, and `rotmg` fills the others with the values the flag implies. Where
the reference `drotmg` loops forever, when `d1` or `d2` is or becomes infinite, `rotmg` stops after
`Rotmg.fuel` rescaling steps.

`Mat m n` is an `m × n` matrix, stored in column-major order with an offset `off` and a leading
dimension `ld ≥ m`, as in the reference BLAS: `A[(i, j)]` is at the index `off + ld * j + i`.
`Mat.ofFn` makes a packed matrix (`off = 0`, `ld = m`), and `Mat.ofLd? a off ld` makes a view of
the array `a`, such as a block of a larger matrix. `A.col j` and `A.row i` are vectors over the
same array, with no copy. `Mat.gemm α A B β C`, for `A : Mat m k`, `B : Mat k n` and
`C : Mat m n`, is `α * A * B + β * C`, over `C`, in the order of the reference BLAS:

```lean
(gemm α A B β C)[(i, j)] =
  if α == 0 then betaMul β C[(i, j)]
  else Nat.fold k (fun l _ s => s + α * B[(l, j)] * A[(i, l)]) (betaMul β C[(i, j)])
```

where `betaMul β v` is `β * v`, or `0` when `β = 0`: as in the reference BLAS, `β = 0` sets `C` to
`0` without reading it, so a `NaN` in `C` doesn't survive, and `α = 0` only scales `C`, without
reading `A` or `B`. `data_gemm` gives the whole array of the result, so the elements outside `C`
are unchanged.

`gemm` works on blocks of 256 rows and 128 terms, and sweeps the rows of a block for two columns
of `C` and four terms at a time, which the C compiler vectorizes. Each element still gets its terms
in the order of the specification. `Mat.gemmNaive` runs the naive loops of the reference BLAS, about
half as fast, and `gemm_eq_gemmNaive` proves that the results are the same to the bit.

The transposed forms of the reference BLAS are `Mat.gemmTN` (`α * Aᵀ * B + β * C`), `Mat.gemmNT`
(`α * A * Bᵀ + β * C`) and `Mat.gemmTT` (`α * Aᵀ * Bᵀ + β * C`), each with the loops of the
reference BLAS for its form and their special cases: `gemmTN` and `gemmTT` sum the products
`A[l, i] * op(B)[l, j]` into `t` and write `α * t + β * C[i, j]`, or `α * t` when `β = 0`, and
leave `C` unchanged when `k = 0` and `β = 1`; `gemmNT` adds the terms `α * B[j, l] * A[i, l]` as
`gemm` does. `gemmTN` computes four elements of a column of `C` per pass over a column of `B`, with
the sums of `gemvT`, at about half the speed of `gemm`. `gemmNT` and `gemmTT` copy `B` into
`Mat.transpose B` and run the kernels of `gemm` and `gemmTN`, which keeps each element's operations
and their order. `getElem_gemmTN`, `getElem_gemmNT` and `getElem_gemmTT` give their elements.

`Mat.gemmtr uplo α A B β C` computes `α * A * B + β * C` on the triangle `uplo` of `C` only, by the
loops of the reference `dgemmtr`, and `Mat.gemmtrTN`, `Mat.gemmtrNT` and `Mat.gemmtrTT` do so for
the transposed forms. As there, they only scale the triangle when `α = 0`, never skip a term, and
have no quick return for `k = 0` and `β = 1`. `gemmtr` and `gemmtrNT` add the terms
`α * op(B)[l, j] * A[i, l]` to `betaMul β C[i, j]` in the order of `l`, as `gemm` does, and
`gemmtrTN` and `gemmtrTT` sum the products `A[l, i] * op(B)[l, j]` into `t` and write
`α * t + β * C[i, j]`, or `α * t` when `β = 0`. `getElem_gemmtr`, `getElem_gemmtrTN`,
`getElem_gemmtrNT` and `getElem_gemmtrTT` give their elements.

Both `gemm` and `gemmNaive` run their kernels on packed matrices, `PMat m n`. A packed `Mat` goes to the kernel as it is,
and a packed `C` is updated in place. Any other matrix is packed into a copy first, one `memmove`
per column, and the columns of the result are copied back into `C`'s array.

The Level 2 routines run directly on any `Mat` and `Vec`, with no packing. Each element gets the
operations of the reference BLAS in its order, although `gemv` and `gemvT` handle four columns of
`A` per loop, and their specifications are exact in the same way:

| Routine | Result | Specification |
|---|---|---|
| `gemv α A x β y` | `α * A * x + β * y`, over `y` | `Nat.fold n (fun j _ s => s + α * x[j] * A[(i, j)]) (betaMul β y[i])` |
| `gemvT α A x β y` | `α * Aᵀ * x + β * y`, over `y` | `betaMul β y[j] + α * Nat.fold m (fun i _ s => s + A[(i, j)] * x[i]) 0` |
| `ger α x y A` | `α * x * yᵀ + A`, over `A` | `A[(i, j)] + x[i] * (α * y[j])`, or `A[(i, j)]` if `α = 0` or `y[j] = 0` |
| `trsv uplo diag A x` | `A⁻¹ * x` for a triangular `A`, over `x` | `getElem_trsv_lower`, `getElem_trsv_upper` |
| `trsvT uplo diag A x` | `A⁻ᵀ * x` for a triangular `A`, over `x` | `getElem_trsvT_upper`, `getElem_trsvT_lower` |
| `trmv uplo diag A x` | `A * x` for a triangular `A`, over `x` | `getElem_trmv_upper`, `getElem_trmv_lower` |
| `trmvT uplo diag A x` | `Aᵀ * x` for a triangular `A`, over `x` | `getElem_trmvT_upper`, `getElem_trmvT_lower` |
| `symv uplo α A x β y` | `α * A * x + β * y` for a symmetric `A`, over `y` | `getElem_symv_upper`, `getElem_symv_lower` |
| `syr uplo α x A` | `α * x * xᵀ + A` on the triangle `uplo` of `A` | `A[(i, j)] + x[i] * (α * x[j])`, or `A[(i, j)]` if `α = 0` or `x[j] = 0` |
| `syr2 uplo α x y A` | `α * x * yᵀ + α * y * xᵀ + A` on the triangle `uplo` of `A` | `A[(i, j)] + x[i] * (α * y[j]) + y[i] * (α * x[j])`, or `A[(i, j)]` if `α = 0` or `x[j] = y[j] = 0` |

These are the general cases. As in the reference BLAS, `gemv` and `gemvT` return `y` when the sum
is empty (`n = 0`, resp. `m = 0`), only scale `y` when `α = 0`, and set it to `0` without reading
it when `β = 0`; `ger` skips the columns with `y[j] = 0`. The `getElem_` lemmas state every case.

`trsv` takes the triangle as a `Uplo` (`.upper` or `.lower`) and the diagonal as a `Diag` (`.unit`
or `.nonUnit`), and reads nothing else of `A`. Its specification is back substitution, in the order
of the column-oriented loops: for the lower triangle, `y = trsv .lower d A x` satisfies

```lean
y[i] = d.apply (Nat.fold i (fun l _ s => s - y[l] * A[(i, l)]) x[i]) A[(i, i)]
```

where `d.apply v a` is `v / a`, or `v` for a unit diagonal. For the upper triangle, the terms run
from `l = n - 1` down to `i + 1`. `trsvT` solves `Aᵀ * y = x` by the dot-product loops of the
reference `dtrsv`: for the upper triangle, `y[j]` subtracts `A[(i, j)] * y[i]` for `i` from `0` up
to `j - 1`, and for the lower triangle for `i` from `n - 1` down to `j + 1`, before the division.

`trmv` and `trmvT` multiply by the triangle in the same loops as the reference `dtrmv`, which
never read an element of `x` they have already overwritten, so their specifications are folds over
`x`: for the upper triangle, `(trmv .upper d A x)[i]` is `d.mul x[i] A[(i, i)]` plus the terms
`x[j] * A[(i, j)]` for `j` from `i + 1` up to `n - 1`, where `d.mul v a` is `v * a`, or `v` for a
unit diagonal. For the lower triangle, the terms run from `j = i - 1` down to `0`. `trmvT` adds the
terms `A[(i, j)] * x[i]` of column `j`, from `i = j - 1` down to `0` for the upper triangle, and
from `i = j + 1` up to `n - 1` for the lower one.

`symv` reads only the triangle `uplo` of the symmetric `A`, in the loops of the reference `dsymv`:
it scales `y` by `β` first (setting it to `0` when `β = 0`, and only scaling it when `α = 0`), and
then each column `j` of the triangle adds `α * x[j] * A[(i, j)]` to the other elements `y[i]` of
the column, and to `y[j]` the diagonal term `α * x[j] * A[(j, j)]` and `α` times the dot product
of the rest of the column with `x`. For the upper triangle, `(symv .upper α A x β y)[i]` is
`betaMul β y[i] + α * x[i] * A[(i, i)] + α * t`, where `t` sums `A[(k, i)] * x[k]` for `k < i`,
followed by the terms `α * x[j] * A[(i, j)]` for `j > i`; for the lower triangle the terms for
`j < i` come first, and the dot product runs over `k > i`.

`syr` and `syr2` update only the triangle `uplo` of `A`, a column at a time, by the loops of the
reference `dsyr` and `dsyr2`, and as there skip the columns with `x[j] = 0` (with `x[j] = y[j] = 0`
for `syr2`).

The band routines take a band matrix in the band storage of the reference BLAS, a plain `Mat`
with a row per diagonal: `gbmv` and `gbmvT` take an `m × n` matrix with `kl` subdiagonals and `ku`
superdiagonals as `A : Mat (kl + ku + 1) n`, whose row `ku + i - j` of column `j` holds the element
`i, j`, and `sbmv`, `tbmv`, `tbmvT`, `tbsv` and `tbsvT` take a symmetric or triangular matrix with
`k` off-diagonals by one triangle as `A : Mat (k + 1) n`, in row `k + i - j` (upper) or `i - j`
(lower). They read only the band, with the loops of the reference `dgbmv`, `dsbmv`, `dtbmv` and
`dtbsv` in their order, and their specifications are those of `gemv`, `symv`, `trmv` and `trsv`
restricted to the band:

| Routine | Result | Specification |
|---|---|---|
| `gbmv kl ku α A x β y` | `α * A * x + β * y` for a band `A`, over `y` | `getElem_gbmv` |
| `gbmvT kl ku α A x β y` | `α * Aᵀ * x + β * y` for a band `A`, over `y` | `getElem_gbmvT` |
| `sbmv uplo α A x β y` | `α * A * x + β * y` for a symmetric band `A`, over `y` | `getElem_sbmv_upper`, `getElem_sbmv_lower` |
| `tbmv uplo diag A x` | `A * x` for a triangular band `A`, over `x` | `getElem_tbmv_upper`, `getElem_tbmv_lower` |
| `tbmvT uplo diag A x` | `Aᵀ * x` for a triangular band `A`, over `x` | `getElem_tbmvT_upper`, `getElem_tbmvT_lower` |
| `tbsv uplo diag A x` | `A⁻¹ * x` for a triangular band `A`, over `x` | `getElem_tbsv_upper`, `getElem_tbsv_lower` |
| `tbsvT uplo diag A x` | `A⁻ᵀ * x` for a triangular band `A`, over `x` | `getElem_tbsvT_upper`, `getElem_tbsvT_lower` |

For instance, `(gbmv kl ku α A x β y)[i]` is `betaMul β y[i]` plus the terms
`α * x[j] * A[(ku + i - j, j)]` for `j` from `i - kl` up to `min (n - 1) (i + ku)`, and
`y = tbsv .lower d A x` satisfies

```lean
y[i] = d.apply (Nat.fold (min i k) (fun t _ s =>
  s - y[i - min i k + t] * A[(min i k - t, i - min i k + t)]) x[i]) A[(0, i)]
```

`blas%` selects them from the views `A.band m kl ku`, `A.upperBand`, `A.unitLowerBand`, …, and
`A.symUpperBand`, `A.symLowerBand`, as it does `gemv`, `trmv`, `trsv` and `symv` from `A`,
`A.upper`, … and `A.symUpper`.

The packed routines take a triangle of an `n × n` matrix packed by columns, as in the reference
BLAS, in a vector `ap : Vec (n * (n + 1) / 2)`, which may have an offset and a stride: the element
`i ≤ j` of the upper triangle is `ap[upIdx j i]`, with `upIdx j i = j * (j + 1) / 2 + i`, and the
element `i ≥ j` of the lower triangle is `ap[loIdx n j i]`. They run the loops of the reference
`dspmv`, `dspr`, `dspr2`, `dtpmv` and `dtpsv` in their order, and their specifications are those of
`symv`, `syr`, `syr2`, `trmv` and `trsv` on the packed elements:

| Routine | Result | Specification |
|---|---|---|
| `spmv uplo α ap x β y` | `α * A * x + β * y` for a symmetric packed `A`, over `y` | `getElem_spmv_upper`, `getElem_spmv_lower` |
| `spr uplo α x ap` | `α * x * xᵀ + A` for a symmetric packed `A`, over `ap` | `getElem_spr_upper`, `getElem_spr_lower` |
| `spr2 uplo α x y ap` | `α * x * yᵀ + α * y * xᵀ + A` for a symmetric packed `A`, over `ap` | `getElem_spr2_upper`, `getElem_spr2_lower` |
| `tpmv uplo diag ap x` | `A * x` for a triangular packed `A`, over `x` | `getElem_tpmv_upper`, `getElem_tpmv_lower` |
| `tpmvT uplo diag ap x` | `Aᵀ * x` for a triangular packed `A`, over `x` | `getElem_tpmvT_upper`, `getElem_tpmvT_lower` |
| `tpsv uplo diag ap x` | `A⁻¹ * x` for a triangular packed `A`, over `x` | `getElem_tpsv_upper`, `getElem_tpsv_lower` |
| `tpsvT uplo diag ap x` | `A⁻ᵀ * x` for a triangular packed `A`, over `x` | `getElem_tpsvT_upper`, `getElem_tpsvT_lower` |

As `syr` and `syr2`, `spr` and `spr2` return `ap` when `α = 0` and skip the columns with
`x[j] = 0` (with `x[j] = y[j] = 0` for `spr2`), as the reference BLAS does. `blas%` selects them
from the views `ap.upperPacked`, `ap.unitLowerPacked`, …, and `ap.symUpperPacked`,
`ap.symLowerPacked`, with `spr` and `spr2` for a target such as `ap.symLowerPacked += α • x * xᵀ`.

The other Level 3 routines also run directly on any `Mat`, update their last argument in place
when its array is not shared, and leave the elements outside the result unchanged:

| Routine | Result | Specification |
|---|---|---|
| `syrk uplo α A β C` | `α * A * Aᵀ + β * C` on the triangle `uplo` of `C` | `Nat.fold k (fun l _ s => if A[(j, l)] == 0 then s else s + α * A[(j, l)] * A[(i, l)]) (betaMul β C[(i, j)])` |
| `syrkT uplo α A β C` | `α * Aᵀ * A + β * C` on the triangle `uplo` of `C` | `α * t + β * C[(i, j)]`, or `α * t` if `β = 0`, for `t = Nat.fold k (fun l _ s => s + A[(l, i)] * A[(l, j)]) 0` |
| `syr2k uplo α A B β C` | `α * A * Bᵀ + α * B * Aᵀ + β * C` on the triangle `uplo` of `C` | `getElem_syr2k` |
| `syr2kT uplo α A B β C` | `α * Aᵀ * B + α * Bᵀ * A + β * C` on the triangle `uplo` of `C` | `getElem_syr2kT` |
| `trsm uplo diag α A B` | `X` with `A * X = α * B`, over `B` | `getElem_trsm_lower`, `getElem_trsm_upper` |
| `trsmRight uplo diag α A B` | `X` with `X * A = α * B`, over `B` | `getElem_trsmRight_upper`, `getElem_trsmRight_lower` |
| `trsmT uplo diag α A B` | `X` with `Aᵀ * X = α * B`, over `B` | `getElem_trsmT_upper`, `getElem_trsmT_lower` |
| `trsmRightT uplo diag α A B` | `X` with `X * Aᵀ = α * B`, over `B` | `getElem_trsmRightT_upper`, `getElem_trsmRightT_lower` |
| `trmm uplo diag α A B` | `α * A * B` for a triangular `A`, over `B` | `getElem_trmm_upper`, `getElem_trmm_lower` |
| `trmmRight uplo diag α A B` | `α * B * A` for a triangular `A`, over `B` | `getElem_trmmRight_upper`, `getElem_trmmRight_lower` |
| `trmmT uplo diag α A B` | `α * Aᵀ * B` for a triangular `A`, over `B` | `getElem_trmmT_upper`, `getElem_trmmT_lower` |
| `trmmRightT uplo diag α A B` | `α * B * Aᵀ` for a triangular `A`, over `B` | `getElem_trmmRightT_upper`, `getElem_trmmRightT_lower` |
| `symm uplo α A B β C` | `α * A * B + β * C` for a symmetric `A`, over `C` | `getElem_symm_upper`, `getElem_symm_lower` |
| `symmRight uplo α A B β C` | `α * B * A + β * C` for a symmetric `A`, over `C` | `getElem_symmRight_upper`, `getElem_symmRight_lower` |

As in the reference `dsyrk`, `syrk` and `syrkT` only scale the triangle when `α = 0`, `syrk` skips
the terms with `A[j, l] = 0`, so that an infinity or a `NaN` in `A` doesn't reach them, and `syrkT`
leaves `C` unchanged when `k = 0` and `β = 1`. `syr2k` and `syr2kT` are the cases of the reference
`dsyr2k`, by the same loops with the two products: `syr2k` adds `A[i, l] * (α * B[j, l]) + B[i, l] *
(α * A[j, l])` for each term, and skips the terms with `A[j, l] = B[j, l] = 0`, and `syr2kT` writes
`β * C[i, j] + α * t₁ + α * t₂` from the two sums of products. As in the reference `dtrsm`, `trsm`
and `trsmRight` set `B` to `0` without reading `A` or `B` when `α = 0`, scale `B` by `α` before
solving, divide by the diagonal, and never skip a zero of `B`. `trsm` solves each column of `B` by
the loops of `trsv`, four columns at a time, so its specification is that of `trsv` on the scaled
column; `trsmRight` is back substitution along the rows, from the columns already solved. `trsmT`
and `trsmRightT` are the `transa = 'T'` cases of `dtrsm`, with the same special cases. `trsmT`
solves each column by dot products, as `trsvT` does, except that for the lower triangle the terms
run up from `i + 1`, as in `dtrsm`. `trsmRightT` gives each element the operations of `dtrsm`, which
divides each solved column by the diagonal, subtracts it from the columns still to solve, and only
then scales it by `α`: its specification is `α` times the solution of `X * Aᵀ = B`, in that order.

The four `trmm` forms are the cases of the reference `dtrmm`, which has no zero skips: as there,
they set `B` to `0` without reading `A` or `B` when `α = 0`, and read neither the other triangle nor
a unit diagonal. `trmm` multiplies each column of `B`, scaled by `α`, by the loops of `trmv`, so
its specification is that of `trmv` on the scaled column. `trmmT` computes each element as a dot
product with its column, scaled by `α` at the end; for the upper triangle the terms run up from
`k = 0`, as in `dtrmm`. `trmmRight` and `trmmRightT` compute one column of `B` at a time: they scale
it by `α * A[j, j]` (by `α` for a unit diagonal), and add `α * A[k, j] * B[i, k]` (`α * A[j, k]` for
`trmmRightT`) for the other columns `k` of the triangle, in the order of `dtrmm`. They take the
columns `j` in an order where the columns they read are still those of `B`, so each element gets
the operations of `dtrmm` in the same order. As in `dtrmm`, `trmmRightT` skips the scaling when
its factor is `1`.

`symm` and `symmRight` are the cases of the reference `dsymm`, and read only the triangle `uplo` of
`A`. As there, they only scale `C` by `β` when `α = 0` (setting it to `0` when `β = 0`), and
otherwise scale each element by `β` when they first reach it, without reading `C` when `β = 0`.
`symm` computes each column of `C` by the loops of `symv`: each element gets `β * C[i, j]`, then
`α * B[i, j] * A[i, i]` and `α` times the dot product of its column of the triangle with `B[:, j]`,
then the terms `α * B[k, j] * A[i, k]` from the rows reached after it. `symmRight` computes one
column of `C` at a time: `β * C[i, j] + α * A[j, j] * B[i, j]`, then `α * A[k, j] * B[i, k]` for
the other columns `k` in increasing order, reading `A[k, j]` from the triangle.

`BLAS.Float32.Vec.dsdot x y` is the dot product of two `Float32` vectors, accumulated in `Float64`
from the products of the elements converted to `Float64`, and `sdsdot sb x y` adds it to `sb` in
`Float64` and rounds the sum to `Float32`, as the reference `dsdot` and `sdsdot` do.

The complex routines compute as the reference BLAS does when gfortran compiles it with its usual
flags, not with the arithmetic of `ComplexFloat`. A product (`BLAS.ComplexFloat64.mul`) is the
textbook formula `(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re)`, except that when both of
its parts are `NaN` it recovers the infinities as `__muldc3` of libgcc does, and a quotient
(`BLAS.ComplexFloat64.div`) is `__divdc3`, Smith's algorithm with scaling and the same recovery
(`__mulsc3` and `__divsc3` in `ComplexFloat32`). A real `r` in a product or quotient with a complex
number is the complex number `(r, 0)`, as the Fortran rules of mixed arithmetic make it, so that
`rot` (`zdrot`) and the `α` of `her` multiply as complex numbers; only `rscal` (`zdscal`) scales
both parts. `NaN` results match as `NaN`s, not in sign or payload. `dotc` multiplies by the
conjugate with its negated imaginary part. `asum` and `iamax` use `|re| + |im|`, `nrm2` is Blue's
algorithm on the real part and then the imaginary part of each element, and `rotg` is the `zrotg` of
`master`. `gemv` scales `y` by `β` (`betaMul`: zeros when `β = 0`) and then adds the columns of `A`;
`gemvT` and `gemvC` add `α` times the `dotu` or `dotc` of each column with `x`; `geru` and `gerc`
skip the columns `j` with `y[j] = 0`, as the reference BLAS does. `hemv`, `her` and `her2` follow
`zhemv`, `zher` and `zher2`: they use only the real part of the diagonal of `A`, `her` and `her2`
set its imaginary part to `0` (even in a column skipped for a zero `x[j]`, or `x[j]` and `y[j]`),
and `her2` adds the `x` term and then the `y` term to each element. The triangular routines run the
loops of `master`, without the zero skips of LAPACK 3.12: `trmv` and `trsv` update the part of `x`
in the triangle by a multiple of each column, from the first column for the upper `trmv` and the
lower `trsv` and from the last one otherwise, and `trmvT`, `trmvC`, `trsvT` and `trsvC` set each
element to a sum over its column, from the diagonal outwards in the products and towards it in the
solves, with the elements of `A` conjugated in `trmvC` and `trsvC`. The band routines run the loops
of `zgbmv`, `zhbmv`, `ztbmv` and `ztbsv` in `master` over the band of each column, in the same way
as their dense counterparts, without the zero skips of LAPACK 3.12 in `ztbmv` and `ztbsv`. The
packed routines run the loops of `zhpmv`, `zhpr`, `zhpr2`, `ztpmv` and `ztpsv` in the same way over
the columns of the packed triangle, with the skips of the columns with `x[j] = 0` (and `y[j] = 0`)
of `zhpr` and `zhpr2`, which still set the imaginary part of their diagonal element to `0`. `gemm`
and its variants run the loops of `zgemm`: with `A` as it is, each column of `C` is scaled by `β`
(`betaMul`) and then gets `mul (mul α b) A[i, l]` for each `l` in increasing order, where `b` is the
element `(l, j)` of `B`, `Bᵀ` or `Bᴴ`; with `A` transposed, each element is `mul α t`, plus `mul β
C[i, j]` unless `β = 0` (even when `β = 1`), where `t` is the sum from `0` of the products in the
order of `l`, and `C` is returned as it is when `α = 0` or `k = 0`, and `β = 1`. `hemm`,
`hemmRight`, `herk`, `herkC`, `her2k` and `her2kC` run the loops of `zhemm`, `zherk` and `zher2k`:
they read only the real part of the diagonal of a Hermitian `A`, `herk` and `her2k` keep the skips
of the terms with `A[j, l] = 0` (and `B[j, l] = 0`) of `master`, multiply by the real `α` and `β` of
`herk` as the complex numbers `(α, 0)` and `(β, 0)`, and set the imaginary part of the diagonal of
`C` to `0` unless they return early. `symm`, `symmRight`, `syrk`, `syrkT`, `syr2k` and `syr2kT` run
the loops of `zsymm`, `zsyrk` and `zsyr2k` in the same way, with nothing conjugated, complex `α` and
`β`, and the diagonal updated as the rest of the triangle. `trmm` and its variants run the loops of
`ztrmm` in `master`, without the zero skips of LAPACK 3.12: each read of `B` in those loops sees an
element they haven't written yet, so these read `B` as it is given and write a copy of it, updated
in place. `trsm` and its variants run the loops of `ztrsm` in `master`, without the zero skips, the
`α = 1` skips and the multiplications by `1 / A[j, j]` of LAPACK 3.12: on the left each column of
`B` is solved for by `trsv` or by the loops of `ztrsm` for the transposed forms, and on the right
their specifications are the solutions of systems for the rows of `B`, solved by the column
operations of `ztrsm` in the same order. They were checked bit for bit against the Netlib BLAS 3.12
compiled with gfortran `-O2`, on random data with infinities, `NaN`s, signed zeros and subnormals
mixed in.

## Conformance

The target is the behavior of the reference BLAS, as in the current `master` branch of
[Reference-LAPACK](https://github.com/Reference-LAPACK/lapack), rather than its last release. Each
routine computes every element with the operations of the reference implementation, in the same
order, so that the result is exact to the bit, and its specification says so. Where a routine still
differs from the reference BLAS, such as `iamax!` counting from `0`, its documentation says how.

## Performance

Speed comes second to proofs, and it is measured rather than promised. On the machines measured
so far, the routines match the reference BLAS on Level 1 and surpass it on Level 2, by 1.1 to 2
times. `gemm` is about 4 times faster than its `dgemm`, `trsm` 2 to 3 times as fast as its `dtrsm`,
`syrk` and `syrkT` 1.2 to 1.9 times as fast as their `dsyrk`, and `trsmRight` 1.2 to 1.5 times as
fast.

Against OpenBLAS on one thread, the Level 1 updates run at about its speed, and the Level 2
routines at 1 to 1.4 times slower on matrices of 1024 rows or more. The reductions such as `dot`
and `iamax` run at about half its speed, since their specifications fix the order of their
operations. `gemm` is about 4 times slower, `trsm` 2 to 4.5 times and `trsmRight` 3 to 8 times.
`syrk` and `syrkT` are the furthest behind, 7 to 11 times slower on matrices of 256 to 1024 rows,
since they don't have a blocked kernel like `gemm`'s yet. OpenBLAS runs on several threads by
default, and this library runs on one, so on a multi-core machine the gap is larger. These figures
are for `Float64`. On `Float32`, whose vectors hold twice as many elements, the reductions fall
further behind OpenBLAS, to about 2.5 to 3.5 times slower, and `gemm` to about 4.5 to 6 times
slower. `scripts/blas_compare.py`, below, measures both comparisons. [TODO.md](TODO.md) lists
possible improvements.

### Compiler options

The library is compiled with Lean's default C compiler options, which target the baseline
instruction set of the platform, so that its binaries run on any machine of that architecture.
They include `-ffp-contract=off`, which keeps the C compiler from fusing a multiplication and an
addition into one rounding: the specifications depend on it. Never compile the library with
`-ffast-math`, `-ffp-contract=fast` or similar options, which change the results.

The lakefile adds `-falign-loops=64`, so that a loop's speed doesn't depend on where unrelated code
moves it. Adding `-march=native` to `moreLeancArgs` in `lakefile.toml` gives a modest speedup on
Level 2 and `gemm`, but the binaries then only run on CPUs like the one that built them.

## Installation

The library is a Batteries cell: it can be imported together with Batteries, and is kept in step
with it. It depends on lean4-scalar-arrays, a Batteries half-cell whose branch of the same name it
follows, on Batteries, and on
[batteries-complex-float](https://github.com/fgdorais/batteries-complex-float), another Batteries
cell, for the complex routines. `BatteriesBLASCompat` imports all of them, so that a clash of
names fails the build. The `main` branch builds against Batteries `main` and its Lean toolchain,
and the `nightly-testing` branch against the copy of Batteries in
[leanprover/downstream-lean4](https://github.com/leanprover/downstream-lean4) and its Lean
nightly. For now, `main` pins Batteries to the commit that batteries-complex-float pins, which has
`Float.copySign`. Releases are tagged `vX.Y.Z`. Add
one to your `lakefile.toml`, or `main` for the latest changes:

```toml
[[require]]
name = "batteries-blas"
git = "https://github.com/fgdorais/batteries-blas"
rev = "main"
```

and `import BatteriesBLAS`. The `blas%` notation is in `BatteriesBLAS.Notation`, which the root
module doesn't import, because it makes `blas%` a keyword. CI builds and tests the library on Linux
(x86_64 and arm64), macOS (arm64) and Windows (x86_64).

## Development

[CONTRIBUTING.md](CONTRIBUTING.md) collects the conventions of the code.

```bash
lake build
```

```bash
lake test
```

The tests in `BatteriesBLASTest` are `#guard` checks that run when the test library is built, so
`lake build` runs them as well, and CI builds with `--wfail`. Both libraries use
`precompileModules`, so the checks call the compiled code of scalar-arrays rather than evaluating
its Lean model.

`lake exe bench [--tsv] [--float32] [size] [rounds]` times the `Float64` routines, or the
`Float32` ones with `--float32`, and compares each with a hand-written `USize` loop where there is
one. It covers one routine of each kind of kernel rather than every routine: `axpy`, `dot`,
`nrm2`, `iamax` and a strided `axpy` on a million elements, `gemv`, `gemvT`, `ger`, `trsv`,
`trsvT`, `symv` and `syr2` at size 512, `gemm`, `gemmTN` and `gemmtr` at 512 and 1024, and
`syrk`, `syrkT`, `trsm`, `trsmRight`, `trsmT`, `trmm`, `symm` and `syr2k` at 512. `lake build`
compiles it so that it keeps up with the API, but CI doesn't run it. To run it on GitHub, add the
`benchmark` label to a pull request, which compares the pull request with its base, or start the
Benchmarks workflow from the Actions tab.

The `Float32` sources, tests and benchmarks, in `BatteriesBLAS/Float32/`,
`BatteriesBLASTest/Float32/` and `BatteriesBLASBench/Float32.lean`, are generated from the `Float64`
versions, and the `ComplexFloat32` ones from `ComplexFloat64`. Make changes in
`BatteriesBLAS/Float64/`, `BatteriesBLAS/ComplexFloat64/`, the matching test directories and
`BatteriesBLASBench/Float64.lean`, then regenerate the single-precision files:

```bash
python3 scripts/generate.py
```

Text that depends on the precision, such as the constants of `nrm2` and test tolerances, is
translated by a table in the script, which fails if such text is left over.
`python3 scripts/generate.py --check` changes nothing and fails if a generated file is out of date;
CI runs it. The generated files are marked `linguist-generated` in `.gitattributes`, so GitHub
collapses them in diffs.

To compare with a C BLAS, such as OpenBLAS or Netlib's reference BLAS, build
`scripts/cblas_bench.c`, which runs the same benchmarks through the CBLAS interface of a shared
library that it loads at run time, and pass both outputs to `scripts/blas_compare.py`:

```
cc -O2 -o cblas_bench scripts/cblas_bench.c -ldl
lake exe bench --tsv > lean.tsv
OPENBLAS_NUM_THREADS=1 ./cblas_bench /usr/lib/x86_64-linux-gnu/libopenblas.so.0 > openblas.tsv
python3 scripts/blas_compare.py lean.tsv OpenBLAS=openblas.tsv
```

For `Float32`, compile `scripts/cblas_bench.c` with `-DSINGLE`, which times `sdot`, `sgemm` and
the other single-precision routines, and run `lake exe bench --tsv --float32`.

This is only a script: the library itself has no C dependency.

You can generate the documentation locally with `lake build BatteriesBLAS:docs` in the `docs`
directory.

-----

* The `BatteriesBLAS` library is copyright © 2026 François G. Dorais. The library is released
  under the [Apache 2.0 license](https://www.apache.org/licenses/LICENSE-2.0). See the file LICENSE
  for additional details.
