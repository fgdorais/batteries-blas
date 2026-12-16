module

public import BatteriesBLAS
import BatteriesBLASBench.Basic

/-! Prototype: column-block parallel gemm with `Task.spawn` (not for merge). -/

open ScalarArray BLAS.Float64
set_option linter.missingDocs false

namespace BLASBench.Par

public section

/-- Columns `j₀ ≤ j < j₀ + w` of `B`, as a view sharing `B`'s array. -/
def colView {k n : Nat} (B : Mat k n) (j₀ w : Nat) : Mat k w :=
  if h : k = 0 ∨ w = 0 ∨ (B.off + B.ld * j₀) + B.ld * (w - 1) + k ≤ B.data.size then
    { data := B.data, off := B.off + B.ld * j₀, ld := B.ld, le_ld := B.le_ld, bound := h }
  else Mat.ofFn fun _ _ => 0

/-- Columns `j₀ ≤ j < j₀ + w` of `C`, copied into a fresh packed array. -/
def colCopy {m n : Nat} (C : Mat m n) (j₀ w : Nat) : Mat m w :=
  let d := C.data.extract (C.off + C.ld * j₀) (C.off + C.ld * j₀ + m * w)
  if h : m = 0 ∨ w = 0 ∨ 0 + m * (w - 1) + m ≤ d.size then
    { data := d, off := 0, ld := m, le_ld := Nat.le_refl _, bound := h }
  else Mat.ofFn fun _ _ => 0

/-- One task: copy C's block, gemm into it, return the block's array. -/
def blockGemm {m n k : Nat} (α : Float) (A : Mat m k) (B : Mat k n) (β : Float) (C : Mat m n)
    (j₀ w : Nat) : Float64Array :=
  (Mat.gemm α A (colView B j₀ w) β (colCopy C j₀ w)).data

/-- As `blockGemm`, on a private copy of `A`'s array (no shared reference counts). -/
def blockGemmOwnA {m n k : Nat} (α : Float) (A : Mat m k) (B : Mat k n) (β : Float) (C : Mat m n)
    (j₀ w : Nat) : Float64Array :=
  let d := A.data.extract 0 A.data.size
  if h : m = 0 ∨ k = 0 ∨ A.off + A.ld * (k - 1) + m ≤ d.size then
    let A' : Mat m k := { data := d, off := A.off, ld := A.ld, le_ld := A.le_ld, bound := h }
    (Mat.gemm α A' (colView B j₀ w) β (colCopy C j₀ w)).data
  else blockGemm α A B β C j₀ w

/-- `gemmPar` with a private copy of `A` per task. -/
def gemmParOwn {m n k : Nat} (p : Nat) (α : Float) (A : Mat m k) (B : Mat k n) (β : Float)
    (C : Mat m n) : Mat m n := Id.run do
  let w := (n + p - 1) / p
  let mut tasks : Array (Nat × Nat × Task Float64Array) := #[]
  for t in [0:p] do
    let j₀ := t * w
    if j₀ < n then
      let wt := min w (n - j₀)
      if t + 1 = p || j₀ + wt = n then
        tasks := tasks.push (j₀, wt, .pure (blockGemmOwnA α A B β C j₀ wt))
      else
            tasks := tasks.push (j₀, wt, Task.spawn (prio := .dedicated) fun _ => blockGemm α A B β C j₀ wt)
  let mut d := C.data
  for (j₀, wt, task) in tasks do
    d := task.get.copySlice 0 d (C.off + C.ld * j₀) (m * wt)
  if h : m = 0 ∨ n = 0 ∨ C.off + C.ld * (n - 1) + m ≤ d.size then
    return { data := d, off := C.off, ld := C.ld, le_ld := C.le_ld, bound := h }
  else return C

/-- `p` tasks over column blocks; C must be packed. -/
def gemmPar {m n k : Nat} (p : Nat) (α : Float) (A : Mat m k) (B : Mat k n) (β : Float)
    (C : Mat m n) : Mat m n := Id.run do
  let w := (n + p - 1) / p
  let mut tasks : Array (Nat × Nat × Task Float64Array) := #[]
  for t in [0:p] do
    let j₀ := t * w
    if j₀ < n then
      let wt := min w (n - j₀)
      if t + 1 = p || j₀ + wt = n then
        -- the last block runs on this thread
        tasks := tasks.push (j₀, wt, .pure (blockGemm α A B β C j₀ wt))
      else
        tasks := tasks.push (j₀, wt, Task.spawn fun _ => blockGemm α A B β C j₀ wt)
  let mut d := C.data
  for (j₀, wt, task) in tasks do
    d := task.get.copySlice 0 d (C.off + C.ld * j₀) (m * wt)
  if h : m = 0 ∨ n = 0 ∨ C.off + C.ld * (n - 1) + m ≤ d.size then
    return { data := d, off := C.off, ld := C.ld, le_ld := C.le_ld, bound := h }
  else return C

/-- `p` column blocks run one after another on this thread. -/
def gemmChunked {m n k : Nat} (p : Nat) (α : Float) (A : Mat m k) (B : Mat k n) (β : Float)
    (C : Mat m n) : Mat m n := Id.run do
  let w := (n + p - 1) / p
  let mut d := C.data
  for t in [0:p] do
    let j₀ := t * w
    if j₀ < n then
      let wt := min w (n - j₀)
      d := (blockGemm α A B β C j₀ wt).copySlice 0 d (C.off + C.ld * j₀) (m * wt)
  if h : m = 0 ∨ n = 0 ∨ C.off + C.ld * (n - 1) + m ≤ d.size then
    return { data := d, off := C.off, ld := C.ld, le_ld := C.le_ld, bound := h }
  else return C

/-- Row blocks: rows `i₀ ≤ i < i₀ + h` of `A` copied packed, `C` rows copied packed. -/
def rowCopy {m n : Nat} (C : Mat m n) (i₀ r : Nat) : Mat r n := Id.run do
  let mut d : Float64Array := .replicate (r * n) 0
  for j in [0:n] do
    d := C.data.copySlice (C.off + C.ld * j + i₀) d (r * j) r
  if h : r = 0 ∨ n = 0 ∨ 0 + r * (n - 1) + r ≤ d.size then
    return { data := d, off := 0, ld := r, le_ld := Nat.le_refl _, bound := h }
  else return Mat.ofFn fun _ _ => 0

def rowBlockGemm {m n k : Nat} (α : Float) (A : Mat m k) (B : Mat k n) (β : Float) (C : Mat m n)
    (i₀ r : Nat) : Float64Array :=
  (Mat.gemm α (rowCopy A i₀ r) B β (rowCopy C i₀ r)).data

/-- `p` tasks over row blocks (as trsmRight / symmRight would need); C packed. -/
def gemmParRows {m n k : Nat} (p : Nat) (α : Float) (A : Mat m k) (B : Mat k n) (β : Float)
    (C : Mat m n) : Mat m n := Id.run do
  let hh := (m + p - 1) / p
  let mut tasks : Array (Nat × Nat × Task Float64Array) := #[]
  for t in [0:p] do
    let i₀ := t * hh
    if i₀ < m then
      let r := min hh (m - i₀)
      if t + 1 = p || i₀ + r = m then
        tasks := tasks.push (i₀, r, .pure (rowBlockGemm α A B β C i₀ r))
      else
        tasks := tasks.push (i₀, r, Task.spawn fun _ => rowBlockGemm α A B β C i₀ r)
  let mut d := C.data
  for (i₀, r, task) in tasks do
    let x := task.get
    for j in [0:n] do
      d := x.copySlice (r * j) d (C.off + C.ld * j + i₀) r
  if h : m = 0 ∨ n = 0 ∨ C.off + C.ld * (n - 1) + m ≤ d.size then
    return { data := d, off := C.off, ld := C.ld, le_ld := C.le_ld, bound := h }
  else return C

def mat (m s : Nat) : Mat m m :=
  .ofFn fun i j => ((i.val * 7 + j.val * 13 + s) % 11).toFloat - 5 + 1/3

/-- A no-op task, to time spawn + get. -/
def spawnCost (q : Nat) : Float := Id.run do
  let mut s := 0
  for i in [0:q] do
    s := s + (Task.spawn fun _ => i.toFloat + 1).get
  return s

def bitEq (x y : Float64Array) : Bool :=
  x.size == y.size && (List.range x.size).all fun i => (x[i]!).toBits == (y[i]!).toBits

def runSize (rounds m : Nat) : IO Unit := do
  let A := mat m 1
  let B := mat m 2
  let C := mat m 3
  let α (q : Nat) := 1.5 + (q - m).toFloat
  let ref := Mat.gemm 1.5 A B 0.5 C
  let flops := (2 * m * m * m).toFloat
  let g (t : Float) := (toString ((flops / (t * 1e6) * 10).round / 10)).take 5
  let t1 ← time rounds m fun q => (Mat.gemm (α q) A B 0.5 C).data[0]!
  let mut line := s!"| {m} | {g t1}"
  for p in [2, 3, 4, 8] do
    let ok := bitEq (gemmPar p 1.5 A B 0.5 C).data ref.data
    let tp ← time rounds m fun q => (gemmPar p (α q) A B 0.5 C).data[0]!
    line := line ++ s!" | {g tp}{if ok then "" else " WRONG"}"
  for p in [4] do
    let ok := bitEq (gemmParOwn p 1.5 A B 0.5 C).data ref.data
    let tp ← time rounds m fun q => (gemmParOwn p (α q) A B 0.5 C).data[0]!
    line := line ++ s!" | {g tp}{if ok then "" else " WRONG"}"
  for p in [4, 8] do
    let ok := bitEq (gemmChunked p 1.5 A B 0.5 C).data ref.data
    let tp ← time rounds m fun q => (gemmChunked p (α q) A B 0.5 C).data[0]!
    line := line ++ s!" | {g tp}{if ok then "" else " WRONG"}"
  for p in [4] do
    let ok := bitEq (gemmParRows p 1.5 A B 0.5 C).data ref.data
    let tp ← time rounds m fun q => (gemmParRows p (α q) A B 0.5 C).data[0]!
    line := line ++ s!" | {g tp}{if ok then "" else " WRONG"}"
  -- copy cost alone: extract + copySlice of all of C
  let tc ← time rounds m fun q =>
    let d := C.data.extract 0 (m * m + q - m)
    (d.copySlice 0 C.data 0 (m * m))[0]!
  IO.println (line ++ s!" | {toString ((tc * 1000).round / 1000)} ms / {toString ((t1 * 1000).round / 1000)} ms |")

/-- A busy loop. -/
def spin (q : Nat) : Float := Id.run do
  let mut x : Float := q.toFloat
  for _ in [0:q] do
    x := x * 1.0000001 + 1e-9
  return x

/-- A busy loop with no constants to convert. -/
def spinU (q : Nat) : Float := Id.run do
  let mut x : UInt64 := q.toUInt64
  for _ in [0:q] do
    x := x * 6364136223846793005 + 1442695040888963407
  return x.toFloat

def concurrencyU (p : Nat) (prio : Task.Priority) (q : Nat) : Float :=
  let ts := (List.range p).map fun i => Task.spawn (prio := prio) fun _ => spinU (q + i)
  ts.foldl (fun s t => s + t.get) 0

def concurrencyU' (p : Nat) (q : Nat) : Float :=
  let ts := (List.range (p - 1)).map fun i => Task.spawn fun _ => spinU (q + i)
  let mine := spinU (q + p)
  ts.foldl (fun s t => s + t.get) mine

def concurrency (p : Nat) (prio : Task.Priority) (q : Nat) : Float :=
  let ts := (List.range p).map fun i => Task.spawn (prio := prio) fun _ => spin (q + i)
  ts.foldl (fun s t => s + t.get) 0

def spawnCostDed (q : Nat) : Float := Id.run do
  let mut s := 0
  for i in [0:q] do
    s := s + (Task.spawn (prio := .dedicated) fun _ => i.toFloat + 1).get
  return s

def main (args : List String) : IO Unit := do
  let nums := args.filterMap String.toNat?
  let rounds := nums[0]?.getD 5
  IO.println s!"hardware concurrency {System.Platform.Internal.getHardwareConcurrency ()}"
  if args.contains "cold" then
    -- One task at a time first: the pool gets one worker.
    let ts ← time 5 1000 fun q => spawnCost q
    IO.println s!"spawn+get of a trivial task, default priority: {ts} µs"
    for p in [4, 4, 4] do
      let u ← time 1 100000000 fun q => concurrencyU p .default q
      let u2 ← time 1 100000000 fun q => concurrencyU p .dedicated q
      IO.println s!"then {p} spinning tasks: default {u} ms, dedicated {u2} ms (1 task: ~{(← time 1 100000000 fun q => concurrencyU 1 .default q)} ms)"
    return
  -- A burst first: the pool grows to the number of cores.
  let w ← time 1 100000000 fun q => concurrencyU 8 .default q
  IO.println s!"warm-up burst of 8 spinning tasks: {w} ms"
  let ts ← time 5 1000 fun q => spawnCost q
  let td ← time 5 1000 fun q => spawnCostDed q
  IO.println s!"spawn+get of a trivial task: default {ts} µs, dedicated {td} µs"
  IO.println "| m | 1 thread | 2 col tasks | 3 | 4 | 8 | 4 dedicated | serial 4 chunks | serial 8 chunks | 4 row tasks | copy C / gemm |"
  IO.println "|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|"
  for m in [64, 128, 256, 512, 1024, 2048] do
    runSize (if m ≥ 2048 then 2 else rounds) m

end
