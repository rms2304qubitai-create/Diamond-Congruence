/-!
# CLB-NFS-01 — The Diamond Congruence, formalized in Lean 4

Self-contained: core Lean 4 only, no Mathlib, no imports. Verified with
Lean 4.31.0. Paste into https://live.lean-lang.org or compile with
`lean DiamondCongruence.lean`.

The fabricated system (prompt definitions D1–D6):
* D1  a partition of n is a weakly decreasing list of positive integers
      summing to n, positions indexed from the largest part;
* D2  weight cycle c = (3, 7, 1, 5), extended 4-periodically;
* D3  r(λ) = #{ i : λ_i ≡ 1 (mod 3) }, counted with multiplicity;
* D4  W(λ) = Σᵢ cᵢ·λᵢ + 5·r(λ);
* D5  ρ(λ) = W(λ) mod 13;
* D6  λ ≡◇ μ  ↔  ρ(λ) = ρ(μ);  C_s(n) = ρ⁻¹(s) ∩ P(n),
      Q(n) = the nonempty classes.

Every theorem below closes by `decide`: the proposition is evaluated to
`true` and that evaluation is re-checked by Lean's trusted kernel, so the
canonical CLB triple

    (q1, q2, q3) = (12, [6, 4, 6, 3, 3, 0, 3, 2, 3, 2, 1, 4, 5], 0)

is machine-certified without trusting any compiled code. (`native_decide`
would also close them, faster, at the price of adding the compiler to the
trusted base.)
-/

namespace Diamond

/-- D2: the weight cycle, 0-indexed — position `i` carries `c_{i+1}`,
so `cycle 0 = 3`, `cycle 1 = 7`, `cycle 2 = 1`, `cycle 3 = 5`, 4-periodic. -/
def cycle (i : Nat) : Nat :=
  match i % 4 with
  | 0 => 3
  | 1 => 7
  | 2 => 1
  | _ => 5

/-- `Σ cycle i · λᵢ` over a part list, positions 0-based at the largest part. -/
def weightedSum : List Nat → Nat → Nat
  | [],     _ => 0
  | p :: l, i => cycle i * p + weightedSum l (i + 1)

/-- D3: the number of parts `≡ 1 (mod 3)`, counted with multiplicity. -/
def rCount : List Nat → Nat
  | []     => 0
  | p :: l => (if p % 3 == 1 then 1 else 0) + rCount l

/-- D4: the diamond weight `W`. -/
def W (l : List Nat) : Nat := weightedSum l 0 + 5 * rCount l

/-- D5: the diamond residue `ρ ∈ {0, …, 12}`. -/
def rho (l : List Nat) : Nat := W l % 13

/-- Enumerate all weakly decreasing lists of positive parts summing to `n`
with every part `≤ maxp`, largest first part emitted first (matching the
Python reference generator). Structural recursion on `fuel` — any
`fuel ≥ n` is complete — keeps the definition kernel-reducible; recursion
on `n` alone would be well-founded rather than structural, and well-founded
definitions do not reduce inside the kernel, which would break every
`decide` below. -/
def partsAux : Nat → Nat → Nat → List (List Nat)
  | _,        0,     _    => [[]]
  | 0,        _ + 1, _    => []
  | fuel + 1, n + 1, maxp =>
      (List.range (min (n + 1) maxp)).reverse.flatMap fun k =>
        (partsAux fuel (n - k) (k + 1)).map ((k + 1) :: ·)

/-- D1: the partitions of `n`, as a list (duplicate-free by construction;
certified below). -/
def partitions (n : Nat) : List (List Nat) := partsAux n n n

/-- `|C_s(n)|`, the size of the diamond class of residue `s`. -/
def classSize (n s : Nat) : Nat :=
  (partitions n).countP (fun l => rho l == s)

/-- The vector `[|C_0(n)|, …, |C_12(n)|]`. -/
def classSizes (n : Nat) : List Nat :=
  (List.range 13).map (classSize n)

/-- Maximum of a list of naturals. -/
def maxList (l : List Nat) : Nat := l.foldl Nat.max 0

/-- Index of the first occurrence of `m` in `l` — this *is* the
smallest-residue tie-break clause of the prompt. -/
def firstIdxEq : List Nat → Nat → Nat
  | [],     _ => 0
  | x :: l, m => if x == m then 0 else firstIdxEq l m + 1

/-! ## The CLB answers for `n = 10` -/

def q2 : List Nat := classSizes 10
def q1 : Nat := q2.countP (fun v => v != 0)
def q3 : Nat := firstIdxEq q2 (maxList q2)

/-! ## Certificates (all kernel-checked)

The theorems mirror the verification protocol of the submission:
cardinality (V2), enumeration soundness, the calibration table (V3),
and the canonical triple (V4). -/

/-- `p(10) = 42`. -/
theorem card_partitions_ten : (partitions 10).length = 42 := by decide

/-- Weak decrease, as a Boolean predicate. -/
def sortedDesc : List Nat → Bool
  | []          => true
  | [_]         => true
  | a :: b :: l => Nat.ble b a && sortedDesc (b :: l)

/-- Soundness of the enumeration: every emitted list is a genuine partition
of 10 — positive parts, weakly decreasing, summing to 10. -/
theorem partitions_ten_wellFormed :
    (partitions 10).all (fun l =>
      (l.foldl (· + ·) 0 == 10) && sortedDesc l
        && l.all (fun p => p != 0)) = true := by decide

/-- No partition is listed twice; with `card_partitions_ten` this gives 42
*distinct* genuine partitions of 10. -/
theorem partitions_ten_nodup :
    (partitions 10).eraseDups.length = 42 := by decide

/-- The `n = 4` calibration table of the prompt, reproduced exactly,
in the emission order of the generator. -/
theorem calibration_table :
    (partitions 4).map (fun l => (l, W l, rho l)) =
      [([4],          17,  4),
       ([3, 1],       21,  8),
       ([2, 2],       20,  7),
       ([2, 1, 1],    24, 11),
       ([1, 1, 1, 1], 36, 10)] := by decide

/-- The canonical class-size vector `q2`. -/
theorem q2_certified :
    q2 = [6, 4, 6, 3, 3, 0, 3, 2, 3, 2, 1, 4, 5] := by decide

/-- `q1 = 12`: exactly twelve nonempty classes. -/
theorem q1_certified : q1 = 12 := by decide

/-- The empty class is precisely `C_5(10)`. -/
theorem class_five_empty : classSize 10 5 = 0 := by decide

/-- The maximum class size 6 is attained at residues 0 and 2 and nowhere
else — so `q3` is decided by the tie-break clause, not by uniqueness. -/
theorem two_way_tie :
    (List.range 13).filter (fun s => q2.getD s 0 == maxList q2)
      = [0, 2] := by decide

/-- `q3 = 0`, via the smallest-residue tie-break. -/
theorem q3_certified : q3 = 0 := by decide

/-- The full CLB triple in one kernel-checked statement. -/
theorem clb_answer :
    (q1, q2, q3)
      = (12, [6, 4, 6, 3, 3, 0, 3, 2, 3, 2, 1, 4, 5], 0) := by decide

/-! ## Interactive checks -/

#eval partitions 4        -- the calibration instance, largest first part first
#eval (q1, q2, q3)        -- (12, [6, 4, 6, 3, 3, 0, 3, 2, 3, 2, 1, 4, 5], 0)
#eval maxList q2          -- 6

end Diamond
