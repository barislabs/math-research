/-
Released under the Apache License, Version 2.0.
Source: https://github.com/barislabs/math-research/tree/a92ab57ae5aa66cd5746835c7c2ce69e50880b37
Research directed by Baris Ari at BarisLabs. The original Lean proof was developed
with OpenAI Codex agents. See the cited release for its credits and provenance.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section RationalEstimator

/-! ## Definitions of the rational estimator -/

namespace BinarySquares

/-- Width cutoff for any summand of a representation of N. -/
def cutoff (N : ℕ) : ℕ := Nat.log 4 (2 * N)

/-- Recover the only possible shorter summand at width `j` from the target residue. -/
def shortCandidate (N m j : ℕ) : ℕ :=
  let q := 2 ^ (m - j)
  ((q * N % (2 ^ m + 1)) / (q - 1)) * (2 ^ j + 1)

/-- The common factor uses period one for labelled tuples and period twelve for sorted tuples. -/
def coeffPeriod (sorted : Bool) : ℕ := if sorted then 12 else 1

end BinarySquares

namespace BinarySquares.Line

open Finset

def indexSum (n : ℕ) : ℤ := n * ((n : ℤ) - 1) / 2

def indexSquareSum (n : ℕ) : ℤ := n * ((n : ℤ) - 1) * (2 * n - 1 : ℤ) / 6

def restore (n : ℕ) (q r : ℤ) (m : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let x := m.1
  let y := m.2.1
  let z := m.2.2
  let i := indexSum n
  let j := indexSquareSum n
  (x + q * i + r * n, y + q * j + r * i,
   z + q ^ 2 * j + 2 * q * r * i + r ^ 2 * n + 2 * q * y + 2 * r * x)

def topLevel (n : ℕ) (a b c : ℤ) : ℕ :=
  if n = 0 then 0 else ((a * (↑(n - 1) : ℤ) + b) / c).toNat

def transposeMoments (n h : ℕ) (m : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (n * h - m.1, indexSum n * h - (m.2.2 - m.1) / 2, n * h ^ 2 - 2 * m.2.1 - m.1)

/-- The Euclidean recursion for the three signed floor moments. -/
def fastMoments (n : ℕ) (a b c : ℤ) : ℤ × ℤ × ℤ :=
  if hc : 0 < c then
    let α := a % c
    let β := b % c
    let h := topLevel n α β c
    restore n (a / c) (b / c)
      (if h = 0 then (0, 0, 0)
       else transposeMoments n h (fastMoments h c (c - β + α - 1) α))
  else (0, 0, 0)
termination_by c.toNat
decreasing_by
  exact (Int.toNat_lt_toNat hc).2 (Int.emod_lt_of_pos a hc)

/-- Evaluate the contribution of a single endpoint from its three floor moments. -/
def stripPrefix (A B C start : ℤ) (m : ℤ × ℤ × ℤ) : ℤ :=
  (A * start + C) * m.1 + A * m.2.1 + B * ((m.2.2 + m.1) / 2)

/-- The least nonnegative residue of the first Bézout coefficient. -/
def carryInv (a m : ℤ) : ℤ := Int.gcdA a m % m

def trimRowStep (lo hi a c : ℤ) : ℤ × ℤ :=
  if 0 < a then (max lo (-(c / a)), hi)
  else if a < 0 then (lo, min hi (c / (-a)))
  else if c < 0 then (1, 0)
  else (lo, hi)

/-- Clip the row interval by each test `a * r + c ≥ 0`, stopping if it becomes empty. -/
def trimRows (lo hi : ℤ) (tests : List (ℤ × ℤ)) : ℤ × ℤ :=
  match tests with
  | [] => (lo, hi)
  | (a, c) :: rest =>
    let bounds := trimRowStep lo hi a c
    if bounds.1 ≤ bounds.2 then trimRows bounds.1 bounds.2 rest else bounds

/-- A rational affine bound on the vertical coordinate with positive denominator. -/
structure PolygonBound where
  a : ℤ
  c : ℤ
  d : ℤ
  d_pos : 0 < d

/-- The numerator of the bound at row `r`. -/
def PolygonBound.num (b : PolygonBound) (r : ℤ) : ℤ :=
  b.a * r + b.c

/-- A row test comparing two bounds, with a unit shift for strict comparison. -/
def polygonCompareTest (x y : PolygonBound) (strict : Bool) : ℤ × ℤ :=
  (x.a * y.d - y.a * x.d, x.c * y.d - y.c * x.d - if strict then 1 else 0)

/-- Choose the first largest or first smallest bound by imposing row tests. -/
def polygonSelect {n : ℕ} (bounds : Fin (n + 1) → PolygonBound)
    (i : Fin (n + 1)) (largest : Bool) : List (ℤ × ℤ) :=
  ((List.finRange (n + 1)).filter (· != i)).map fun j =>
    if largest then polygonCompareTest (bounds i) (bounds j) (decide (j < i))
    else polygonCompareTest (bounds j) (bounds i) (decide (j < i))

/-- Evaluate a single bounded strip by clipping rows and subtracting the two floor prefixes. -/
def polygonStrip (lo hi : ℤ) (lower upper : PolygonBound) (tests : List (ℤ × ℤ))
    (A B C : ℤ) : ℤ :=
  let (a, b) := trimRows lo hi (polygonCompareTest upper lower false :: tests)
  let n := (b - a + 1).toNat
  stripPrefix A B C a (fastMoments n upper.a (upper.num a) upper.d) -
    stripPrefix A B C a (fastMoments n lower.a (lower.num a - 1) lower.d)

/-- Evaluate the numerator of the polygon sum by one clipped strip per pair of bounds. -/
def fastPolygonSum {l u : ℕ} (lo hi : ℤ) (lower : Fin (l + 1) → PolygonBound)
    (upper : Fin (u + 1) → PolygonBound) (tests : List (ℤ × ℤ)) (A B C : ℤ) : ℤ :=
  ∑ p : Fin (l + 1) × Fin (u + 1),
    polygonStrip lo hi (lower p.1) (upper p.2)
      (tests ++ polygonSelect lower p.1 true ++ polygonSelect upper p.2 false) A B C

/-- The three kinds of constraints obtained by isolating the vertical variable. -/
structure RegionSplit where
  lower : List PolygonBound
  upper : List PolygonBound
  rows : List (ℤ × ℤ)

def regionSplit : List (ℤ × ℤ × ℤ) → RegionSplit
  | [] => ⟨[], [], []⟩
  | (a, b, c) :: rest =>
    let cuts := regionSplit rest
    if hb : 0 < b then
      { cuts with lower := ⟨-a, -c, b, hb⟩ :: cuts.lower }
    else if hb : b < 0 then
      { cuts with upper := ⟨a, c, -b, neg_pos.mpr hb⟩ :: cuts.upper }
    else
      { cuts with rows := (a, c) :: cuts.rows }

def regionFamily (head : PolygonBound) (tail : List PolygonBound)
    (i : Fin (tail.length + 1)) : PolygonBound :=
  (head :: tail).get i

/-- Evaluate an affine lattice weight subject to vertical bounds and additional affine tests. -/
def fastRegionSum (lo hi : ℤ) (lower upper : PolygonBound) (tests : List (ℤ × ℤ × ℤ))
    (A B C den : ℤ) : ℚ :=
  let cuts := regionSplit tests
  (fastPolygonSum lo hi (regionFamily lower cuts.lower) (regionFamily upper cuts.upper)
    cuts.rows A B C : ℚ) / (den : ℚ)

/-- Count the permutations of the width pattern, retaining each placement once. -/
def placementWeight (m i j l : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin 4))).image
    fun (σ : Equiv.Perm (Fin 4)) => ![l, j, i, m] ∘ σ).card

/-- A rational affine weight on the two integer coordinates of a carry. -/
structure NineForm where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  pos : 0 < d

/-- Compare two affine weights, with a unit shift when the comparison is strict. -/
def nineCompareTest (x y : NineForm) (strict : Bool) : ℤ × ℤ × ℤ :=
  (x.a * y.d - y.a * x.d, x.b * y.d - y.b * x.d,
    x.c * y.d - y.c * x.d - (if strict then 1 else 0))

/-- The tests for a nonnegative winning weight, with ties decided by the index. -/
def ninePiece (forms : Fin 9 → NineForm) (tests : List (ℤ × ℤ × ℤ))
    (i : Fin 9) : List (ℤ × ℤ × ℤ) :=
  let w := forms i
  tests ++ (w.a, w.b, w.c) :: (((List.finRange 9).filter (· != i)).map fun j =>
    nineCompareTest (forms j) w (decide (j < i)))

/-- Evaluate the clipped minimum by summing one affine region for each possible winner. -/
def fastNineSum (lo hi : ℤ) (lower upper : PolygonBound) (forms : Fin 9 → NineForm)
    (tests : List (ℤ × ℤ × ℤ)) : ℚ :=
  ∑ i : Fin 9, fastRegionSum lo hi lower upper (ninePiece forms tests i)
    (forms i).a (forms i).b (forms i).c (forms i).d

abbrev Affine := ℤ × ℤ × ℤ

def affineScale (c : ℤ) (F : Affine) : Affine := (c * F.1, c * F.2.1, c * F.2.2)

def affineSub (F G : Affine) : Affine := (F.1 - G.1, F.2.1 - G.2.1, F.2.2 - G.2.2)

def toNineForm (F : Affine) (d : ℤ) (hd : 0 < d) : NineForm :=
  ⟨F.1, F.2.1, F.2.2, d, hd⟩

def middlePair (I : ℤ) : NineForm × NineForm :=
  (⟨0, 0, I, 2, by decide⟩, ⟨0, 0, I, 1, by decide⟩)

def endpointPair (I : ℤ) (F : Affine) (k a W : ℤ) : NineForm × NineForm :=
  if hk : 0 < k then
    (toNineForm (affineSub F (0, 0, a * W)) k hk,
      toNineForm (affineSub (affineScale 2 F) (0, 0, a * W)) (2 * k)
        (mul_pos (by decide : (0 : ℤ) < 2) hk))
  else middlePair I

def endpointTests (F : Affine) (k a W : ℤ) : List Affine :=
  if k = 0 then
    [affineSub (affineScale 2 F) (0, 0, a * W), affineSub (0, 0, a * W - 1) F]
  else []

def carryNumerators (J B a N w0 q t0 p m : ℤ) : Affine × Affine :=
  let S : Affine := (-(B + 1) * q - J * p, -J * m, N - (B + 1) * w0 - J * t0)
  let f := affineSub (p, m, t0) S
  (f, affineSub (affineScale a S) f)

def gapSub (U L : NineForm) : NineForm :=
  toNineForm
    (affineSub (affineScale L.d (U.a, U.b, U.c)) (affineScale U.d (L.a, L.b, L.c)))
    (U.d * L.d) (mul_pos U.pos L.pos)

def linePairs (D I J B a b N w0 q t0 p m : ℤ) : Fin 3 → NineForm × NineForm :=
  let F := carryNumerators J B a N w0 q t0 p m
  ![middlePair I, endpointPair I F.1 b a D, endpointPair I F.2 (a - b) a J]

def gapIndex : Fin 9 ≃ Fin 3 × Fin 3 := (finProdFinEquiv (m := 3) (n := 3)).symm

/-- Upper-minus-lower affine forms, with the lower index varying first. -/
def gapForms (D I J B a b N w0 q t0 p m : ℤ) : Fin 9 → NineForm :=
  fun i =>
    let R := linePairs D I J B a b N w0 q t0 p m
    gapSub (R (gapIndex i).1).2 (R (gapIndex i).2).1

/-- Integer affine gates for the constant eliminated coordinates. -/
def gapTests (D _I J B a b N w0 q t0 p m : ℤ) : List (ℤ × ℤ × ℤ) :=
  let F := carryNumerators J B a N w0 q t0 p m
  endpointTests F.1 b a D ++ endpointTests F.2 (a - b) a J

/-- Compute the rational carry sum by polygon recurrences. -/
def fastCarrySum (D I J B a b N : ℤ) : ℚ :=
  let A := B + 1
  let C := J + 1
  let g : ℤ := Int.gcd a b
  let d : ℤ := Int.gcd C g
  let e : ℤ := Int.gcd A d
  if e ∣ N then
    let q := d / e
    let m := g / d
    let w0 := ((N / e) * carryInv (A / e) q) % q
    let inv := carryInv (C / d) m
    let t0 := (inv * ((N - A * w0) / d)) % m
    let p := (-inv * (A / e)) % m
    let left := -((w0 - B / 2) / q)
    let right := (B - 1 - w0) / q
    if hm : 0 < m then
      let lower : PolygonBound := ⟨-p, -t0, m, hm⟩
      let upper : PolygonBound := ⟨-p, N / J - t0, m, hm⟩
      (Int.gcd a b : ℚ) / (a : ℚ) *
        fastNineSum left right lower upper
          (gapForms D I J B a b N w0 q t0 p m) (gapTests D I J B a b N w0 q t0 p m)
    else 0
  else 0

/-- Compute the mixed-width estimate using only the active largest widths. -/
def fastEstimateThrough (N M : ℕ) : ℚ :=
  let active := (Icc 1 M).filter fun m => 4 ^ m ≤ 2 * N ∧ N < 4 * 4 ^ m
  ∑ m ∈ active, ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 (min i (m - 1)), ∑ l ∈ Icc 1 j,
    (placementWeight m i j l : ℚ) *
      fastCarrySum (2 ^ m) (2 ^ i) (2 ^ j) (2 ^ l) (2 ^ (m - j) - 1) (2 ^ (i - j) - 1) N

/-- A monomial stored as its degree and integer coefficient. -/
abbrev BlockTerm := ℕ × ℤ

/-- Multiply two monomial lists by distributing every pair of terms. -/
def blockMul (xs ys : List BlockTerm) : List BlockTerm :=
  xs.flatMap fun x => ys.map fun y => (x.1 + y.1, x.2 * y.2)

/-- Multiply the first `h` factors, starting from the constant one. -/
def blockProduct (f : ℕ → List BlockTerm) : ℕ → List BlockTerm
  | 0 => [(0, 1)]
  | h + 1 => blockMul (blockProduct f h) (f h)

/-- Form the numerator using one binomial and, when sorted, one geometric sum per entry. -/
def blockNumeratorTerms (sorted : Bool) (h L : ℕ) : List BlockTerm :=
  let binomial := blockProduct (fun i => [(0, 1), (L + (if sorted then i else 0), -1)]) h
  if sorted then
    blockMul binomial (blockProduct (fun i =>
      (List.range (12 / (i + 1))).map fun j => ((i + 1) * j, 1)) h)
  else binomial

/-- Compute a binomial by a product with `k` factors and an exact division. -/
def blockChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- Evaluate the reciprocal contribution at one numerator degree. -/
def blockCoeffWeight (p h n k : ℕ) : ℤ :=
  if k ≤ n ∧ p ∣ n - k then (blockChoose (h - 1 + (n - k) / p) (h - 1) : ℤ) else 0

/-- Evaluate the sparse block count without constructing a polynomial or enumerating its degree. -/
def fastBlockCount (sorted : Bool) (h m n : ℕ) : ℕ :=
  let L := 2 ^ (m - 1)
  let s := n / (2 ^ m + 1)
  if (2 ^ m + 1) ∣ n ∧ h * L ≤ s then
    ((blockNumeratorTerms sorted h L).map fun x =>
      x.2 * blockCoeffWeight (coeffPeriod sorted) h (s - h * L) x.1).sum.toNat
  else 0

def shortWidthTest (z w : ℕ) : Prop :=
  let bound := 2 ^ w
  let divisor := bound + 1
  let x := z / divisor
  z = 0 ∨ (0 < z ∧ 0 < w ∧ 2 ^ (w - 1) ≤ x ∧ x < bound ∧ z = x * divisor)

instance decidableShortWidthTest (z w : ℕ) : Decidable (shortWidthTest z w) := by
  unfold shortWidthTest
  infer_instance

/-- Filter the one residue candidate per shorter width by direct arithmetic tests. -/
def fastShortList (N m : ℕ) : Finset ℕ :=
  ((range m).image (shortCandidate N m)).filter fun z =>
    let w := (Nat.digits 2 z).length / 2
    z ≤ N ∧ shortWidthTest z w ∧ w < m ∧ (2 ^ m + 1) ∣ N - z

/-- Compute the exceptional contribution from the unique possible largest width. -/
def fastCorrection (sorted : Bool) (N : ℕ) : ℕ :=
  if N = 0 then 1 else if N < 4 then 0 else
    let m := Nat.log 4 N
    fastBlockCount sorted 4 m N +
      (if sorted then 1 else 4) * ∑ z ∈ fastShortList N m, fastBlockCount sorted 3 m (N - z)

/-- Add the exact exceptional count to the fast rational mixed-width estimate. -/
def fastEstimate (sorted : Bool) (N : ℕ) : ℚ :=
  let mixed := fastEstimateThrough N (cutoff N)
  (fastCorrection sorted N : ℚ) + (if sorted then mixed / 24 else mixed)

end BinarySquares.Line

end RationalEstimator

public section

/-!
# Estimating representation counts by four binary squares

Baris Ari directed the research at BarisLabs. OpenAI Codex agents developed the
mathematics, formalised the proofs, wrote the evaluator and performed independent
agent review. The question follows Conjecture 14 in Madhusudan, Nowotka, Rajasekaran
and Shallit (MFCS 2018, p. 18:13). The polynomial identity for bounded partitions
is classical (DLMF 26.9.4 and 26.9.6).

Start with the line estimate. Split tuples with three or four
longest words by width. Decode any shorter summand by its width and a residue.
Shift the longest coefficients and count them by a polynomial. Clearing denominators
and expanding the reciprocal reduces the coefficient to a finite sum of binomials.
-/

/-!
# From width patterns to the two counts of sums of four binary squares

The question following Conjecture 14, MFCS 2018, p. 18:13.
Research directed by Baris Ari at BarisLabs. OpenAI Codex agents developed
the arguments, checked the counting conventions and formalised the proofs.

The first two parts establish the mixed-count bounds and width-sum estimate.
For the bridge we identify each tuple's unique width assignment. Four small
sets cover the tuples with a zero or a repeated summand. Each remaining
sorted tuple contributes exactly 24 positive ordered tuples. Restoring
the exceptional representations gives estimates for the two full counts.
-/

/-!
# Counting four binary squares with at most two longest blocks

Madhusudan, Nowotka, Rajasekaran and Shallit, MFCS 2018 p. 18:13,
ask about counts with and without order (OEIS A290335 and A298731).
We prove an explicit lower bound even with distinct positive summands.
The family also contributes to the mixed count because the second
summand has strictly smaller binary length than the largest.

Choose three widths. A line of possible coefficient triples supplies
one parameter. Splitting the coefficient at the repeated width supplies
another. Strictly increasing tuples count each unordered sum only once.
The theorem positive_iff_digits checks the binary-word interpretation.

For the upper bound, encode the sorted tuple a,b,c,d by the block of c and
the block of a prefixed with a one after padding it to the width of b.
The sum b+d determines the largest width. A residue then determines b.
Finally take all permutations, counting each ordered tuple only once.

Research directed by Baris Ari, BarisLabs. OpenAI Codex agents developed
and formalised the argument.
-/

/-!
The four binary square construction starts from integer coefficients near the middle of
the shorter blocks. After rounding the total of the coefficients, the remaining equations
describe an affine line. Centred division locates a point on the line with small corrections.
-/

namespace BinarySquares

/-- Division with a remainder of magnitude at most half the divisor. -/
private theorem line_centered_division (n m : ℤ) (hm : 0 < m) :
    ∃ q r : ℤ, n = m * q + r ∧ -m ≤ 2 * r ∧ 2 * r ≤ m := by
  let t := n + m / 2
  have hid := Int.emod_add_mul_ediv t m
  have hl := Int.emod_nonneg t hm.ne'
  have hu := Int.emod_lt_of_pos t hm
  refine ⟨t / m, t % m - m / 2, ?_, ?_, ?_⟩ <;> dsimp only [t] at * <;> omega

/-- Small changes of the two unweighted sums yield a line of bounded corrections. -/
private theorem line_offsets (B C δ e : ℤ) (hC : C = 32 ∨ C = 128)
    (hB : 16 * C ≤ B) (hδl : -B ≤ 2 * δ) (hδu : 2 * δ ≤ B)
    (hel : 0 ≤ e) (heu : e ≤ C) :
    ∃ a : ℕ, C * B ≤ 524288 * (a : ℤ) ∧
    ∃ U V W : Fin a → ℤ, Function.Injective U ∧ ∀ i,
      U i + V i + W i = δ ∧ C * U i + 16 * V i + W i = e ∧
      -19 * B ≤ 32 * U i ∧ 32 * U i ≤ 19 * B ∧
      -25 * B ≤ 16 * V i ∧ 16 * V i ≤ 25 * B ∧
      -B ≤ 16 * W i ∧ 16 * W i ≤ B := by
  -- Eliminating the short coefficient leaves a congruence modulo 15 for the long one.
  let inv : ℤ := if C = 32 then 1 else 13
  let coef : ℤ := if C = 32 then 2 else 110
  let residue := inv * (e - δ)
  have hinv : (C - 1) * inv = 1 + 15 * coef := by
    rcases hC with rfl | rfl <;> decide
  let step := 15 * (C - 16)
  let radius := B / (32 * C)
  have hrad : 0 ≤ radius := by
    dsimp [radius]
    rcases hC with rfl | rfl <;> omega
  let a := (2 * radius + 1).toNat
  have ha : (a : ℤ) = 2 * radius + 1 := Int.toNat_of_nonneg (by omega)
  have hsize : C * B ≤ 524288 * (a : ℤ) := by
    rw [ha]
    dsimp [radius]
    rcases hC with rfl | rfl <;> omega
  obtain ⟨q, r, hq, hrl, hru⟩ :=
    line_centered_division (e - 16 * δ - (C - 16) * residue) step (by dsimp [step]; omega)
  let shift (i : Fin a) : ℤ := (i.val : ℤ) - radius
  let U (i : Fin a) := residue + 15 * (q + shift i)
  let V (i : Fin a) := -coef * (e - δ) - (C - 1) * (q + shift i)
  let W (i : Fin a) := δ - U i - V i
  refine ⟨a, hsize, U, V, W, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    dsimp [U, shift] at hij
    omega
  intro i
  have hi : (i.val : ℤ) < (a : ℤ) := by exact_mod_cast i.isLt
  have hil : -radius ≤ shift i := by dsimp [shift]; omega
  have hiu : shift i ≤ radius := by dsimp [shift]; omega
  have hsum : U i + V i + W i = δ := by dsimp only [W]; omega
  have hslope : (C - 1) * U i + 15 * V i = e - δ := by
    dsimp only [U, V, residue]
    linear_combination (e - δ) * hinv
  have hweighted : C * U i + 16 * V i + W i = e := by
    linear_combination hslope + hsum
  -- The remaining error absorbs both the centred remainder and the free shift.
  have herror : 15 * W i = step * shift i - r := by
    dsimp only [step] at hq ⊢
    dsimp only [U] at hweighted hsum
    linear_combination 16 * hsum - hweighted - hq
  have ⟨hWl, hWu⟩ : -B ≤ 16 * W i ∧ 16 * W i ≤ B := by
    dsimp only [step] at herror hrl hru
    dsimp only [radius] at hil hiu
    rcases hC with rfl | rfl <;> omega
  have hU : (C - 16) * U i = e - 16 * δ + 15 * W i := by
    linear_combination hweighted - 16 * hsum
  have ⟨hUl, hUu⟩ : -19 * B ≤ 32 * U i ∧ 32 * U i ≤ 19 * B := by
    rcases hC with rfl | rfl <;> omega
  exact ⟨hsum, hweighted, hUl, hUu, by omega, by omega, hWl, hWu⟩

/-- The initial coefficients have the required margins before rounding the sum. -/
private theorem line_centre (N D M B p h s : ℤ)
    (hp : (p = 2 ∧ s = 48) ∨ (p = 8 ∧ s = 3))
    (hh : h = 1 ∨ h = 2) (hD : 262144 ≤ D) (hM : M = 16 * B) (hd : D = p * M)
    (lo : (128 * h + 6 + s) * D ^ 2 ≤ 256 * N)
    (hi : 256 * N ≤ (256 * h - 6 + s) * D ^ 2) :
    ∃ x y z E : ℤ, N = (D + 1) * x + (M + 1) * y + (B + 1) * z + E ∧
      0 ≤ E ∧ E ≤ D ∧ (512 * h + 22) * D ≤ 1024 * x ∧
      1024 * x ≤ (1024 * h - 22) * D ∧ y = 12 * B ∧
      3 * (3 - h) * B - 3 ≤ 4 * z ∧ 4 * z ≤ 3 * (3 - h) * B := by
  have hDpos : 0 < D := by omega
  have hscale : 32 * B ≤ D ∧ 0 < B := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let y := 12 * B
  let z := (3 * (3 - h) * B) / 4
  let n := N - (M + 1) * y - (B + 1) * z
  let x := n / (D + 1)
  let E := n % (D + 1)
  have hz : 3 * (3 - h) * B - 3 ≤ 4 * z ∧ 4 * z ≤ 3 * (3 - h) * B := by
    dsimp [z]
    omega
  have hzpos : 0 ≤ z ∧ 2 * z ≤ 3 * B := by rcases hh with rfl | rfl <;> omega
  have hyz : y + z ≤ D := by dsimp [y]; omega
  have hMy : 256 * M * y = s * D ^ 2 := by
    rw [hd, hM]
    dsimp [y]
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hsmallSquare : (32 * B) ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (by omega) hscale.1 2
  have hBz : 2048 * B * z ≤ 3 * D ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hzpos.2 hscale.2.le, hsmallSquare]
  have hsq : 10240 * D ≤ D ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by omega) hDpos.le
  have hElo : 0 ≤ E := Int.emod_nonneg n (by omega)
  have hEhi : E ≤ D := Int.le_of_lt_add_one (Int.emod_lt_of_pos n (by omega))
  have hEq : N = (D + 1) * x + (M + 1) * y + (B + 1) * z + E := by
    have hadd := Int.emod_add_mul_ediv n (D + 1)
    dsimp only [E, x, n] at hadd ⊢
    omega
  -- Compare after multiplying through by D + 1 to avoid estimating x separately.
  have hmargin : 0 ≤ (1024 * h - 22) * D ∧ (512 * h + 22) * D ≤ 1046 * D := by
    rcases hh with rfl | rfl <;> omega
  refine ⟨x, y, z, E, hEq, hElo, hEhi, ?_, ?_, rfl, hz⟩
  · apply (mul_le_mul_iff_right₀ (show 0 < D + 1 by omega)).mp
    nlinarith only [lo, hEq, hMy, hBz, hyz, hEhi, hsq, hmargin.2, hDpos]
  · apply (mul_le_mul_iff_right₀ (show 0 < D + 1 by omega)).mp
    have hypos : 0 ≤ y := by dsimp [y]; omega
    nlinarith only [hi, hEq, hMy, hElo, hypos, hzpos.1, hmargin.1,
      mul_nonneg hscale.2.le hzpos.1, sq_nonneg D]

/-- Construct a uniformly large family by rounding the total and varying one coefficient. -/
theorem line_family (N D M B p h s : ℤ)
    (hp : (p = 2 ∧ s = 48) ∨ (p = 8 ∧ s = 3))
    (hh : h = 1 ∨ h = 2) (hD : 262144 ≤ D) (hM : M = 16 * B) (hd : D = p * M)
    (lo : (128 * h + 6 + s) * D ^ 2 ≤ 256 * N)
    (hi : 256 * N ≤ (256 * h - 6 + s) * D ^ 2) :
    ∃ a : ℕ, D ≤ 524288 * (a : ℤ) ∧
    ∃ X Y Z : Fin a → ℤ, Function.Injective X ∧ ∀ i,
      (D + 1) * X i + (M + 1) * Y i + (B + 1) * Z i = N ∧
      M ≤ 2 * Y i ∧ Y i < M ∧
      (h = 1 → D ≤ 2 * X i ∧ X i < D ∧
        1024 * (Z i - B) ≥ 3 * D ∧ 1024 * (2 * B - Z i) ≥ 3 * D) ∧
      (h = 2 → B ≤ 2 * Z i ∧ Z i < B ∧
        1024 * (X i - D) ≥ 3 * D ∧ 1024 * (2 * D - X i) ≥ 3 * D) := by
  obtain ⟨x, y, z, E, hEq, hElo, hEhi, hXlo, hXhi, hy, hzlo, hzhi⟩ :=
    line_centre N D M B p h s hp hh hD hM hd lo hi
  let C := 16 * p
  have hC : C = 32 ∨ C = 128 := by dsimp [C]; omega
  have hCB : D = C * B := by rw [hd, hM]; dsimp [C]; ring
  have ⟨hwide, hnarrow, hBlarge⟩ : 32 * B ≤ D ∧ D ≤ 128 * B ∧ 16 * C ≤ B := by
    rcases hC with hc | hc <;> rw [hc] at hCB ⊢ <;> omega
  have hB : 0 < B := by omega
  -- Centred division of the original error specifies both correction equations.
  obtain ⟨e, δ, hE, hδl, hδu⟩ := line_centered_division E B hB
  have hel : 0 ≤ e := by
    by_contra! he
    nlinarith only [hE, hElo, hδu, hB,
      mul_le_mul_of_nonneg_left (show e ≤ -1 by omega) hB.le]
  have heu : e ≤ C := by
    by_contra! he
    nlinarith only [hE, hEhi, hδl, hCB, hB,
      mul_le_mul_of_nonneg_left (show C + 1 ≤ e by omega) hB.le]
  obtain ⟨a, ha, U, V, W, hinj, hstep⟩ := line_offsets B C δ e hC hBlarge hδl hδu hel heu
  rw [← hCB] at ha
  refine ⟨a, ha, fun i => x + U i, fun i => y + V i, fun i => z + W i,
    fun _ _ H => hinj (Int.add_left_cancel H), ?_⟩
  intro i
  dsimp only
  obtain ⟨hsum, hweighted, hul, huu, hvl, hvu, hwl, hwu⟩ := hstep i
  have hstepEq : (D + 1) * U i + (M + 1) * V i + (B + 1) * W i = E := by
    rw [hCB, hM, hE]
    linear_combination B * hweighted + hsum
  refine ⟨by linear_combination hstepEq - hEq, by omega, by omega, ?_, ?_⟩
  all_goals rintro rfl; omega

/-!
Split the repeated-width coefficient into two increasing blocks. The first
block is the smallest possible block plus its rank. The sum at the greatest
width identifies the original triple, and its first split block or the smallest
width's first split block then recovers the rank.
-/

/-- A positive integer made of two copies of the same binary block. -/
def Positive (n : ℕ) : Prop :=
  0 < n ∧ ∃ w x : ℕ, 0 < w ∧ 2 ^ (w - 1) ≤ x ∧ x < 2 ^ w ∧ n = x * (2 ^ w + 1)

/-- An increasing tuple of four positive binary squares of sum `N`. -/
def Represents (N : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (a, b, c, d) := v
  Positive a ∧ Positive b ∧ Positive c ∧ Positive d ∧
    a < b ∧ b < c ∧ c < d ∧ a + b + c + d = N

/-- A sorted representation whose second summand has shorter binary length than its last. -/
def Mixed (N : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (a, b, c, d) := v
  (a = 0 ∨ Positive a) ∧ (b = 0 ∨ Positive b) ∧
    (c = 0 ∨ Positive c) ∧ (d = 0 ∨ Positive d) ∧
    a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a + b + c + d = N ∧
    (Nat.digits 2 b).length < (Nat.digits 2 d).length

/-- The finite set of all mixed representations of the target. -/
noncomputable def mixedSet (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := by
  classical
  let r := Finset.range (N + 1)
  exact (r ×ˢ r ×ˢ r ×ˢ r).filter (Mixed N)

/-- A number above twice a positive number has greater binary length. -/
private theorem digits_length_lt_of_twice_lt {b d : ℕ} (hb : 0 < b) (hbd : 2 * b < d) :
    (Nat.digits 2 b).length < (Nat.digits 2 d).length := by
  let w := (Nat.digits 2 b).length
  have hw : 0 < w := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hb.ne')
  have hlo : 2 ^ (w - 1) ≤ b :=
    (Nat.lt_digits_length_iff (by decide) b).1 (show w - 1 < w by omega)
  apply (Nat.lt_digits_length_iff (by decide) d).2
  change 2 ^ w ≤ d
  calc
    2 ^ w = 2 ^ (w - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hw]
    _ ≤ d := by omega

/-- A positive distinct representation with a twofold gap is mixed. -/
private theorem mixed_of_represents {N : ℕ} {v : ℕ × ℕ × ℕ × ℕ}
    (hr : Represents N v) (hbd : 2 * v.2.1 < v.2.2.2) : Mixed N v := by
  rcases v with ⟨a, b, c, d⟩
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd, hsum⟩ := hr
  exact ⟨Or.inr ha, Or.inr hb, Or.inr hc, Or.inr hd, hab.le, hbc.le, hcd.le, hsum,
    digits_length_lt_of_twice_lt hb.1 hbd⟩

/-- Different powers of two have a ratio of at least two. -/
private theorem twice_le_scale {F G : ℤ} (hf : ∃ k : ℕ, F = 2 ^ k)
    (hg : ∃ k : ℕ, G = 2 ^ k) (hlt : F < G) : 2 * F ≤ G := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  have hfg : f < g := (pow_lt_pow_iff_right₀ (by decide : (1 : ℤ) < 2)).mp hlt
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) hfg

private def squareValue (F x : ℤ) : ℕ := (x * (F + 1)).toNat

/-- The integer value is unchanged by conversion to a natural number. -/
private theorem square_cast {F x : ℤ} (hF : 0 < F) (hx : F ≤ 2 * x) :
    (squareValue F x : ℤ) = x * (F + 1) := by
  exact Int.toNat_of_nonneg (mul_nonneg (by omega) (by omega))

/-- An eligible block gives a positive binary square. -/
private theorem square_positive {F x : ℤ} (hF : 1 < F) (hpow : ∃ k : ℕ, F = 2 ^ k)
    (hl : F ≤ 2 * x) (hu : x < F) : Positive (squareValue F x) := by
  have hcast := square_cast (by omega : 0 < F) hl
  have hprod : 0 < x * (F + 1) := mul_pos (by omega) (by omega)
  obtain ⟨_ | w, hk⟩ := hpow
  · simp at hk
    omega
  have hx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  refine ⟨by omega, w + 1, x.toNat, by omega, ?_, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    rw [pow_succ] at hk
    exact_mod_cast (show (2 : ℤ) ^ w ≤ (x.toNat : ℤ) by omega)
  · exact_mod_cast (show (x.toNat : ℤ) < (2 : ℤ) ^ (w + 1) by rwa [hx, ← hk])
  · exact_mod_cast (show (squareValue F x : ℤ) = x.toNat * ((2 : ℤ) ^ (w + 1) + 1) by
      rwa [hx, ← hk])

/-- Values at one scale increase strictly with the block. -/
private theorem square_lt_same {F x y : ℤ} (hF : 0 < F) (hx : F ≤ 2 * x)
    (hlt : x < y) : squareValue F x < squareValue F y := by
  have hs := mul_lt_mul_of_pos_right hlt (show 0 < F + 1 by omega)
  rwa [← square_cast hF hx, ← square_cast hF (show F ≤ 2 * y by omega),
    Int.ofNat_lt] at hs

/-- A longer block's square exceeds twice any shorter block's square. -/
private theorem square_twice_lt_scale {F G x y : ℤ} (hF : 0 < F) (hFG : 2 * F ≤ G)
    (hx : F ≤ 2 * x) (hxu : x < F) (hy : G ≤ 2 * y) :
    2 * squareValue F x < squareValue G y := by
  have hgap : 2 * (squareValue F x : ℤ) < (squareValue G y : ℤ) := by
    rw [square_cast hF hx, square_cast (by omega : 0 < G) hy, ← mul_assoc]
    -- Compare the largest shorter value with the smallest value at scale `2 * F`.
    calc
      (2 * x) * (F + 1) ≤ (2 * (F - 1)) * (F + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      _ < F * (2 * F + 1) := by nlinarith only [hF]
      _ ≤ y * (G + 1) := mul_le_mul (by omega) (by omega) (by omega) (by omega)
  exact_mod_cast hgap

/-- A shorter block's square precedes a longer block's square. -/
private theorem square_lt_scale {F G x y : ℤ} (hF : 0 < F) (hFG : 2 * F ≤ G)
    (hx : F ≤ 2 * x) (hxu : x < F) (hy : G ≤ 2 * y) :
    squareValue F x < squareValue G y := by
  have hgap := square_twice_lt_scale hF hFG hx hxu hy
  omega

/-- At a fixed scale the square identifies its block. -/
private theorem square_eq_blocks {F x y : ℤ} (hF : 0 < F) (hx : F ≤ 2 * x)
    (hy : F ≤ 2 * y) (heq : squareValue F x = squareValue F y) : x = y := by
  apply mul_right_cancel₀ (by omega : F + 1 ≠ 0)
  rw [← square_cast hF hx, ← square_cast hF hy, heq]

private def firstBlock (F c j : ℤ) : ℤ := max ((F + 1) / 2) (c - F + 1) + j

/-- The margin gives enough ranks for strictly increasing pairs. -/
private theorem split_bounds {D F c j : ℤ} (hD : 262144 ≤ D) (hj : 0 ≤ j)
    (hjr : 1024 * j < D) (hl : 1024 * (c - F) ≥ 3 * D)
    (hu : 1024 * (2 * F - c) ≥ 3 * D) :
    F ≤ 2 * firstBlock F c j ∧ firstBlock F c j < c - firstBlock F c j ∧
      c - firstBlock F c j < F := by
  unfold firstBlock
  omega

/-- Fixing the coefficient and first block determines the split rank. -/
private theorem rank_injective {count : ℕ} (F c : ℤ) :
    Function.Injective (fun j : Fin count => firstBlock F c j.val) := by
  intro j j' hj
  exact Fin.ext (Int.ofNat_inj.mp (Int.add_left_cancel hj))

/-- Splitting the repeated scale yields distinct sorted quadruples in the mixed count. -/
theorem split_family_mixed (N : ℕ) (D M B h : ℤ)
    (hD : 262144 ≤ D) (hB : 2048 ≤ B) (bm : B < M) (md : M < D)
    (d₂ : ∃ k : ℕ, D = 2 ^ k) (m₂ : ∃ k : ℕ, M = 2 ^ k) (b₂ : ∃ k : ℕ, B = 2 ^ k)
    (hh : h = 1 ∨ h = 2) (a : ℕ) (ha : D ≤ 524288 * (a : ℤ))
    (X Y Z : Fin a → ℤ) (hx : Function.Injective X)
    (good : ∀ i,
      (D + 1) * X i + (M + 1) * Y i + (B + 1) * Z i = (N : ℤ) ∧
      M ≤ 2 * Y i ∧ Y i < M ∧
      (h = 1 → D ≤ 2 * X i ∧ X i < D ∧
        1024 * (Z i - B) ≥ 3 * D ∧ 1024 * (2 * B - Z i) ≥ 3 * D) ∧
      (h = 2 → B ≤ 2 * Z i ∧ Z i < B ∧
        1024 * (X i - D) ≥ 3 * D ∧ 1024 * (2 * D - X i) ≥ 3 * D)) :
    ∃ S : Finset (ℕ × ℕ × ℕ × ℕ), (∀ v ∈ S, Represents N v ∧ Mixed N v) ∧
      D ^ 2 ≤ 536870912 * (S.card : ℤ) := by
  let count := (D.toNat + 1023) / 1024
  have count_cast : (count : ℤ) = (D + 1023) / 1024 := by
    simp [count, Int.toNat_of_nonneg (by omega : 0 ≤ D)]
  have rank_lt (j : Fin count) : 1024 * (j.val : ℤ) < D := by
    have := j.isLt
    omega
  have hBM := twice_le_scale b₂ m₂ bm
  have hMD := twice_le_scale m₂ d₂ md
  have hB₀ : 0 < B := by omega
  have hM₀ : 0 < M := by omega
  have hD₀ : 0 < D := by omega
  have finish (f : Fin a × Fin count → ℕ × ℕ × ℕ × ℕ) (hf : Function.Injective f)
      (rep : ∀ t, Represents N (f t) ∧ 2 * (f t).2.1 < (f t).2.2.2) :
      ∃ S : Finset (ℕ × ℕ × ℕ × ℕ), (∀ v ∈ S, Represents N v ∧ Mixed N v) ∧
        D ^ 2 ≤ 536870912 * (S.card : ℤ) := by
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro v hv
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨(rep t).1, mixed_of_represents (rep t).1 (rep t).2⟩
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    have hcount : D ≤ 1024 * (count : ℤ) := by omega
    have hm := mul_le_mul ha hcount (le_of_lt hD₀) (show 0 ≤ 524288 * (a : ℤ) by positivity)
    nlinarith only [hm]
  rcases hh with rfl | rfl
  · have xbounds (i : Fin a) := (good i).2.2.2.1 rfl
    let u (i : Fin a) (j : Fin count) := firstBlock B (Z i) j.val
    let v (i : Fin a) (j : Fin count) := Z i - u i j
    have bounds (i : Fin a) (j : Fin count) : B ≤ 2 * u i j ∧ u i j < v i j ∧ v i j < B :=
      split_bounds hD (by positivity) (rank_lt j) (xbounds i).2.2.1 (xbounds i).2.2.2
    let f (t : Fin a × Fin count) :=
      (squareValue B (u t.1 t.2), squareValue B (v t.1 t.2),
        squareValue M (Y t.1), squareValue D (X t.1))
    apply finish f
    · rintro ⟨i, j⟩ ⟨i', j'⟩ eq
      have hi : i = i' := hx (square_eq_blocks hD₀ (xbounds i).1 (xbounds i').1
        (congrArg (fun t => t.2.2.2) eq))
      subst i'
      have hu : u i j = u i j' := square_eq_blocks hB₀ (bounds i j).1 (bounds i j').1
        (congrArg Prod.fst eq)
      exact Prod.ext rfl (rank_injective B (Z i) hu)
    · rintro ⟨i, j⟩
      obtain ⟨hl, huv, hvu⟩ := bounds i j
      obtain ⟨sum, hyl, hyu, _⟩ := good i
      have hvl : B ≤ 2 * v i j := by omega
      refine ⟨?_, square_twice_lt_scale hB₀ (by omega) hvl hvu (xbounds i).1⟩
      refine ⟨square_positive (by omega) b₂ hl (huv.trans hvu),
        square_positive (by omega) b₂ hvl hvu, square_positive (by omega) m₂ hyl hyu,
        square_positive (by omega) d₂ (xbounds i).1 (xbounds i).2.1,
        square_lt_same hB₀ hl huv, square_lt_scale hB₀ hBM hvl hvu hyl,
        square_lt_scale hM₀ hMD hyl hyu (xbounds i).1, ?_⟩
      change squareValue B (u i j) + squareValue B (v i j) + squareValue M (Y i) +
        squareValue D (X i) = N
      apply Int.ofNat_inj.mp
      push_cast
      rw [square_cast hB₀ hl, square_cast hB₀ hvl, square_cast hM₀ hyl,
        square_cast hD₀ (xbounds i).1, ← sum]
      dsimp [v]
      ring
  · have zbounds (i : Fin a) := (good i).2.2.2.2 rfl
    let u (i : Fin a) (j : Fin count) := firstBlock D (X i) j.val
    let v (i : Fin a) (j : Fin count) := X i - u i j
    have bounds (i : Fin a) (j : Fin count) : D ≤ 2 * u i j ∧ u i j < v i j ∧ v i j < D :=
      split_bounds hD (by positivity) (rank_lt j) (zbounds i).2.2.1 (zbounds i).2.2.2
    let f (t : Fin a × Fin count) :=
      (squareValue B (Z t.1), squareValue M (Y t.1),
        squareValue D (u t.1 t.2), squareValue D (v t.1 t.2))
    apply finish f
    · rintro ⟨i, j⟩ ⟨i', j'⟩ eq
      obtain ⟨hl, huv, _⟩ := bounds i j
      obtain ⟨hl', huv', _⟩ := bounds i' j'
      have hu : u i j = u i' j' := square_eq_blocks hD₀ hl hl'
        (congrArg (fun t => t.2.2.1) eq)
      have hv : v i j = v i' j' := square_eq_blocks hD₀ (by omega) (by omega)
        (congrArg (fun t => t.2.2.2) eq)
      have hi : i = i' := hx (by change X i - u i j = X i' - u i' j' at hv; omega)
      subst i'
      exact Prod.ext rfl (rank_injective D (X i) hu)
    · rintro ⟨i, j⟩
      obtain ⟨hl, huv, hvu⟩ := bounds i j
      obtain ⟨sum, hyl, hyu, _⟩ := good i
      have hvl : D ≤ 2 * v i j := by omega
      refine ⟨?_, square_twice_lt_scale hM₀ hMD hyl hyu hvl⟩
      refine ⟨square_positive (by omega) b₂ (zbounds i).1 (zbounds i).2.1,
        square_positive (by omega) m₂ hyl hyu, square_positive (by omega) d₂ hl (huv.trans hvu),
        square_positive (by omega) d₂ hvl hvu,
        square_lt_scale hB₀ hBM (zbounds i).1 (zbounds i).2.1 hyl,
        square_lt_scale hM₀ hMD hyl hyu hl, square_lt_same hD₀ hl huv, ?_⟩
      change squareValue B (Z i) + squareValue M (Y i) + squareValue D (u i j) +
        squareValue D (v i j) = N
      apply Int.ofNat_inj.mp
      push_cast
      rw [square_cast hB₀ (zbounds i).1, square_cast hM₀ hyl, square_cast hD₀ hl,
        square_cast hD₀ hvl, ← sum]
      dsimp [v]
      ring

/-- Triples with a margin at the repeated scale yield distinct sorted quadruples. -/
theorem split_family (N : ℕ) (D M B h : ℤ)
    (hD : 262144 ≤ D) (hB : 2048 ≤ B) (bm : B < M) (md : M < D)
    (d₂ : ∃ k : ℕ, D = 2 ^ k) (m₂ : ∃ k : ℕ, M = 2 ^ k) (b₂ : ∃ k : ℕ, B = 2 ^ k)
    (hh : h = 1 ∨ h = 2) (a : ℕ) (ha : D ≤ 524288 * (a : ℤ))
    (X Y Z : Fin a → ℤ) (hx : Function.Injective X)
    (good : ∀ i,
      (D + 1) * X i + (M + 1) * Y i + (B + 1) * Z i = (N : ℤ) ∧
      M ≤ 2 * Y i ∧ Y i < M ∧
      (h = 1 → D ≤ 2 * X i ∧ X i < D ∧
        1024 * (Z i - B) ≥ 3 * D ∧ 1024 * (2 * B - Z i) ≥ 3 * D) ∧
      (h = 2 → B ≤ 2 * Z i ∧ Z i < B ∧
        1024 * (X i - D) ≥ 3 * D ∧ 1024 * (2 * D - X i) ≥ 3 * D)) :
    ∃ S : Finset (ℕ × ℕ × ℕ × ℕ), (∀ v ∈ S, Represents N v) ∧
      D ^ 2 ≤ 536870912 * (S.card : ℤ) := by
  obtain ⟨S, hS, hc⟩ := split_family_mixed N D M B h hD hB bm md d₂ m₂ b₂ hh a ha X Y Z hx good
  exact ⟨S, fun v hv => (hS v hv).1, hc⟩

/-- A positive binary square has two copies of one canonical binary block. -/
theorem positive_iff_digits (n : ℕ) :
    Positive n ↔ 0 < n ∧ ∃ x : ℕ, Nat.digits 2 n = Nat.digits 2 x ++ Nat.digits 2 x := by
  let repeatBlock (x : ℕ) := x * (2 ^ (Nat.digits 2 x).length + 1)
  have repeat_digits (x : ℕ) :
      Nat.digits 2 (repeatBlock x) = Nat.digits 2 x ++ Nat.digits 2 x := by
    dsimp [repeatBlock]
    rw [Nat.digits_append_digits (by decide), Nat.mul_add, Nat.mul_one,
      Nat.mul_comm x (2 ^ (Nat.digits 2 x).length), Nat.add_comm]
  have hb : 1 < (2 : ℕ) := by decide
  simp_rw [← repeat_digits, Nat.digits_inj_iff]
  constructor
  · rintro ⟨hn, w, x, hw, hlo, hhi, rfl⟩
    have h₁ := (Nat.lt_digits_length_iff hb x).2 hlo
    have h₂ := (Nat.digits_length_le_iff hb x).2 hhi
    have hlen : (Nat.digits 2 x).length = w := by omega
    exact ⟨hn, x, by dsimp [repeatBlock]; rw [hlen]⟩
  · rintro ⟨hn, x, rfl⟩
    have hx : x ≠ 0 := by
      intro hz
      simp [repeatBlock, hz] at hn
    let w := (Nat.digits 2 x).length
    have hw : 0 < w := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hx)
    refine ⟨hn, w, x, hw, ?_, (Nat.digits_length_le_iff hb x).1 le_rfl, rfl⟩
    exact (Nat.lt_digits_length_iff hb x).1 (show w - 1 < w by omega)

/-- The least admissible power of two also satisfies the lower endpoint. -/
private theorem covering_scale (N : ℕ) (hN : 2 ^ 36 ≤ N) :
    ∃ k : ℕ, let D : ℤ := 262144 * 2 ^ k
      137 * D ^ 2 ≤ 256 * (N : ℤ) ∧ 256 * (N : ℤ) ≤ 554 * D ^ 2 := by
  let upper (k : ℕ) : Prop := 256 * (N : ℤ) ≤ 554 * (262144 * 2 ^ k) ^ 2
  have hex : ∃ k, upper k := by
    refine ⟨N, ?_⟩
    dsimp [upper]
    have hpow : (N : ℤ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
    have hone : (1 : ℤ) ≤ 2 ^ N := one_le_pow₀ (by decide)
    nlinarith [sq_nonneg ((2 : ℤ) ^ N - 1)]
  have hn : (68719476736 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hk : Nat.find hex with
  | zero =>
    norm_num
    omega
  | succ k =>
    -- Doubling D multiplies its square by four, and 4 * 137 ≤ 554.
    have hk' : ¬upper k := Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self k)
    dsimp [upper] at hk'
    rw [pow_succ (2 : ℤ) k]
    nlinarith [sq_nonneg ((2 : ℤ) ^ k)]

/-- The four possible block patterns cover the full scale interval. -/
private theorem choose_blocks {t q : ℤ} (lo : 137 * q ≤ t) (hi : t ≤ 554 * q) :
    ∃ p h s : ℤ, ((p = 2 ∧ s = 48) ∨ (p = 8 ∧ s = 3)) ∧ (h = 1 ∨ h = 2) ∧
      (128 * h + 6 + s) * q ≤ t ∧ t ≤ (256 * h - 6 + s) * q := by
  by_cases h₁ : t ≤ 253 * q
  · refine ⟨8, 1, 3, Or.inr ⟨rfl, rfl⟩, Or.inl rfl, ?_, ?_⟩ <;> norm_num <;> omega
  by_cases h₂ : t ≤ 298 * q
  · refine ⟨2, 1, 48, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, ?_, ?_⟩ <;> norm_num <;> omega
  by_cases h₃ : t ≤ 509 * q
  · refine ⟨8, 2, 3, Or.inr ⟨rfl, rfl⟩, Or.inr rfl, ?_, ?_⟩ <;> norm_num <;> omega
  · refine ⟨2, 2, 48, Or.inl ⟨rfl, rfl⟩, Or.inr rfl, ?_, ?_⟩ <;> norm_num <;> omega

/-- From `2^36` onward, there are at least `N / 2^31` distinct mixed representations. -/
theorem four_distinct_mixed_lower (N : ℕ) (hN : 2 ^ 36 ≤ N) :
    ∃ S : Finset (ℕ × ℕ × ℕ × ℕ), (∀ v ∈ S, Represents N v ∧ Mixed N v) ∧
      N ≤ 2 ^ 31 * S.card := by
  obtain ⟨k, hlo, hhi⟩ := covering_scale N hN
  let e : ℤ := 2 ^ k
  let D : ℤ := 262144 * e
  change 137 * D ^ 2 ≤ 256 * (N : ℤ) at hlo
  change 256 * (N : ℤ) ≤ 554 * D ^ 2 at hhi
  have he : 1 ≤ e := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  have hD : 262144 ≤ D := by dsimp [D]; omega
  have d₂ : ∃ j : ℕ, D = 2 ^ j := ⟨k + 18, by norm_num [D, e, pow_add]; ring⟩
  obtain ⟨p, h, s, hp, hh, lo, hi⟩ := choose_blocks hlo hhi
  have finish (M B : ℤ) (hB : 2048 ≤ B) (hM : M = 16 * B) (hd : D = p * M)
      (m₂ : ∃ j : ℕ, M = 2 ^ j) (b₂ : ∃ j : ℕ, B = 2 ^ j) :
      ∃ S : Finset (ℕ × ℕ × ℕ × ℕ), (∀ v ∈ S, Represents N v ∧ Mixed N v) ∧
        N ≤ 2 ^ 31 * S.card := by
    have bm : B < M := by omega
    have md : M < D := by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    obtain ⟨a, ha, X, Y, Z, hx, good⟩ := line_family N D M B p h s hp hh hD hM hd lo hi
    obtain ⟨S, hS, hc⟩ := split_family_mixed N D M B h hD hB bm md d₂ m₂ b₂ hh a ha X Y Z hx good
    have bound : (N : ℤ) ≤ 2147483648 * (S.card : ℤ) := by nlinarith [sq_nonneg D]
    exact ⟨S, hS, by exact_mod_cast bound⟩
  rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · refine finish (131072 * e) (8192 * e) (by omega) (by ring) (by dsimp [D]; ring) ?_ ?_
    · exact ⟨k + 17, by norm_num [e, pow_add]; ring⟩
    · exact ⟨k + 13, by norm_num [e, pow_add]; ring⟩
  · refine finish (32768 * e) (2048 * e) (by omega) (by ring) (by dsimp [D]; ring) ?_ ?_
    · exact ⟨k + 15, by norm_num [e, pow_add]; ring⟩
    · exact ⟨k + 11, by norm_num [e, pow_add]; ring⟩

/-- From `2^36` onward, there are at least `N / 2^31` distinct sorted representations. -/
theorem four_distinct_lower (N : ℕ) (hN : 2 ^ 36 ≤ N) :
    ∃ S : Finset (ℕ × ℕ × ℕ × ℕ), (∀ v ∈ S, Represents N v) ∧ N ≤ 2 ^ 31 * S.card := by
  obtain ⟨S, hS, hc⟩ := four_distinct_mixed_lower N hN
  exact ⟨S, fun v hv => (hS v hv).1, hc⟩

/-- From `2^36` onward, the mixed count is at least `N / 2^31`. -/
theorem mixed_lower (N : ℕ) (hN : 2 ^ 36 ≤ N) : N ≤ 2 ^ 31 * (mixedSet N).card := by
  obtain ⟨S, hS, hc⟩ := four_distinct_mixed_lower N hN
  have hs : S ⊆ mixedSet N := by
    rintro ⟨a, b, c, d⟩ hv
    obtain ⟨hr, hm⟩ := hS _ hv
    obtain ⟨_, _, _, _, _, _, _, hsum⟩ := hr
    simp only [mixedSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range_succ_iff]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hm⟩
  exact hc.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hs))

/-!
The code stores the coefficient of `c` and encodes the width of `b` together with
the coefficient of `a`. After recovering `a` and `c`, the residual sum determines
the width of `d`. A modular calculation then recovers the two remaining entries.
-/

def blockWidth (n : ℕ) : ℕ := (Nat.digits 2 n).length / 2

private def blockCoeff (n : ℕ) : ℕ := n / (2 ^ blockWidth n + 1)

/-- Dividing binary length by two preserves weak order. -/
private theorem width_mono : Monotone blockWidth :=
  fun _ _ h => Nat.div_le_div_right (Nat.le_length_digits_le 2 _ _ h)

/-- The digit description also covers zero, whose repeated block is empty. -/
private theorem square_digits {n : ℕ} (hn : n = 0 ∨ Positive n) :
    ∃ x : ℕ, Nat.digits 2 n = Nat.digits 2 x ++ Nat.digits 2 x := by
  rcases hn with rfl | hn
  · exact ⟨0, by simp⟩
  exact ((positive_iff_digits n).mp hn).2

/-- A square has even length, including zero. -/
private theorem digits_length_eq {n : ℕ} (hn : n = 0 ∨ Positive n) :
    (Nat.digits 2 n).length = 2 * blockWidth n := by
  obtain ⟨x, hx⟩ := square_digits hn
  rw [blockWidth, hx, List.length_append]
  omega

/-- The canonical coefficient has exactly the prescribed width and recovers the value. -/
private theorem coeff_spec {n : ℕ} (hn : n = 0 ∨ Positive n) :
    (Nat.digits 2 (blockCoeff n)).length = blockWidth n ∧
      n = blockCoeff n * (2 ^ blockWidth n + 1) := by
  obtain ⟨x, hx⟩ := square_digits hn
  have hw : (Nat.digits 2 x).length = blockWidth n := by
    rw [blockWidth, hx, List.length_append]
    omega
  rw [Nat.digits_append_digits (by decide), Nat.digits_inj_iff, hw] at hx
  have hv : n = x * (2 ^ blockWidth n + 1) := by
    rw [mul_add, mul_one, mul_comm, add_comm, ← hx]
  have hc : blockCoeff n = x := by
    unfold blockCoeff
    conv_lhs => lhs; rw [hv]
    exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)
  rw [hc]
  exact ⟨hw, hv⟩

/-- The block fits into the given width. -/
private theorem coeff_lt {n : ℕ} (hn : n = 0 ∨ Positive n) : blockCoeff n < 2 ^ blockWidth n :=
  (Nat.digits_length_le_iff (by decide) _).mp (coeff_spec hn).1.le

/-- The block determines both its width and the original square. -/
private theorem blockCoeff_inj {n n' : ℕ} (hn : n = 0 ∨ Positive n)
    (hn' : n' = 0 ∨ Positive n') (h : blockCoeff n = blockCoeff n') : n = n' := by
  have hw : blockWidth n = blockWidth n' := by
    rw [← (coeff_spec hn).1, ← (coeff_spec hn').1, h]
  exact (coeff_spec hn).2.trans (by rw [h, hw]; exact (coeff_spec hn').2.symm)

/-- Unequal widths force uniqueness by reduction modulo the longer block's factor. -/
private theorem pair_coeffs {j m x y x' y' : ℕ} (hjm : j < m)
    (hx : x < 2 ^ j) (hx' : x' < 2 ^ j)
    (hs : x * (2 ^ j + 1) + y * (2 ^ m + 1) = x' * (2 ^ j + 1) + y' * (2 ^ m + 1)) :
    x = x' ∧ y = y' := by
  let K := 2 ^ (m - j)
  have hK : 1 < K := by
    have hp := Nat.pow_lt_pow_right (show 1 < (2 : ℕ) by decide)
      (show 0 < m - j by omega)
    simpa [K] using hp
  have hpow : K * 2 ^ j = 2 ^ m := by
    change (2 : ℕ) ^ (m - j) * 2 ^ j = 2 ^ m
    rw [← pow_add, Nat.sub_add_cancel hjm.le]
  have hrel : K * (2 ^ j + 1) = (2 ^ m + 1) + (K - 1) := by
    rw [Nat.mul_add, Nat.mul_one, hpow]
    omega
  -- After scaling by K, the smaller coefficient gives a residue below the modulus.
  have residue (a b : ℕ) (ha : a < 2 ^ j) :
      K * (a * (2 ^ j + 1) + b * (2 ^ m + 1)) % (2 ^ m + 1) = (K - 1) * a := by
    have hlt : (K - 1) * a < 2 ^ m + 1 := by
      calc
        (K - 1) * a ≤ K * 2 ^ j := Nat.mul_le_mul (Nat.sub_le _ _) ha.le
        _ = 2 ^ m := hpow
        _ < 2 ^ m + 1 := Nat.lt_succ_self _
    calc
      _ = ((K - 1) * a + (2 ^ m + 1) * (a + K * b)) % (2 ^ m + 1) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm K a, Nat.mul_assoc, hrel]
        congr 1
        ring
      _ = _ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hmod := congrArg (fun t => K * t % (2 ^ m + 1)) hs
  rw [residue x y hx, residue x' y' hx'] at hmod
  have he := Nat.eq_of_mul_eq_mul_left (show 0 < K - 1 by omega) hmod
  rw [he, Nat.add_left_cancel_iff] at hs
  exact ⟨he, Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ _) hs⟩

private def mixedCode (v : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let (a, b, c, _) := v
  (blockCoeff c, 2 ^ blockWidth b + blockCoeff a)

/-- The leading power of two identifies the band, and subtraction recovers the offset. -/
private theorem recover_code {n n' k k' : ℕ} (hn : n = 0 ∨ Positive n)
    (hn' : n' = 0 ∨ Positive n') (hw : blockWidth n ≤ k) (hw' : blockWidth n' ≤ k')
    (he : 2 ^ k + blockCoeff n = 2 ^ k' + blockCoeff n') :
    k = k' ∧ blockCoeff n = blockCoeff n' := by
  have hc := (coeff_lt hn).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hc' := (coeff_lt hn').trans_le (Nat.pow_le_pow_right (by decide) hw')
  have band {i j p q : ℕ} (hp : p < 2 ^ i) (hh : 2 ^ i + p = 2 ^ j + q) : j ≤ i := by
    by_contra! hij
    have ht := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at ht
    omega
  have hk := le_antisymm (band hc' he.symm) (band hc he)
  exact ⟨hk, by simpa [hk] using he⟩

/-- Extract the representation from its membership proof. -/
private theorem mixed_of_mem {N : ℕ} {v : ℕ × ℕ × ℕ × ℕ} (hv : v ∈ mixedSet N) :
    Mixed N v := by
  classical
  exact (Finset.mem_filter.mp hv).2

/-- On squares, a strict length gap gives a strict width gap. -/
private theorem width_lt_of_length_lt {b d : ℕ} (hb : b = 0 ∨ Positive b)
    (hd : d = 0 ∨ Positive d) (h : (Nat.digits 2 b).length < (Nat.digits 2 d).length) :
    blockWidth b < blockWidth d := by
  rw [digits_length_eq hb, digits_length_eq hd] at h
  omega

/-- A square wider than k has value at least twice the square of 2^k. -/
private theorem smaller_scale_bound {d k : ℕ} (hd : d = 0 ∨ Positive d)
    (hkd : k < blockWidth d) : 2 * (2 ^ k) ^ 2 ≤ d := by
  rw [← pow_mul, ← pow_succ', ← Nat.lt_digits_length_iff (by decide), digits_length_eq hd]
  omega

/-- As b ≤ d, the sum b + d is below the least possible square of any longer width. -/
private theorem residual_width_le {b d b' d' : ℕ}
    (hd : d = 0 ∨ Positive d) (hd' : d' = 0 ∨ Positive d')
    (hbd : b ≤ d) (hs : b + d = b' + d') : blockWidth d' ≤ blockWidth d := by
  by_contra! h
  have hsmall := smaller_scale_bound hd' h
  have hbig : d < (2 ^ blockWidth d) ^ 2 := by
    rw [← pow_mul, ← Nat.digits_length_le_iff (by decide), digits_length_eq hd]
    omega
  omega

/-- Recover a and c first, then the two remaining coefficients via the residual sum. -/
private theorem mixedCode_inj {N : ℕ} :
    Set.InjOn mixedCode (↑(mixedSet N) : Set (ℕ × ℕ × ℕ × ℕ)) := by
  rintro ⟨a, b, c, d⟩ hmem ⟨a', b', c', d'⟩ hmem' he
  obtain ⟨ha, hb, hc, hd, hab, hbc, hcd, hs, hjm⟩ := mixed_of_mem hmem
  obtain ⟨ha', hb', hc', hd', hab', hbc', hcd', hs', _⟩ := mixed_of_mem hmem'
  obtain ⟨hj, hea⟩ := recover_code ha ha' (width_mono hab) (width_mono hab') (congrArg Prod.snd he)
  have ea := blockCoeff_inj ha ha' hea
  have ec := blockCoeff_inj hc hc' (congrArg Prod.fst he)
  have hpair : b + d = b' + d' := by omega
  have hwidth := width_lt_of_length_lt hb hd hjm
  have hm := le_antisymm (residual_width_le hd' hd (hbc'.trans hcd') hpair.symm)
    (residual_width_le hd hd' (hbc.trans hcd) hpair)
  rw [(coeff_spec hb).2, (coeff_spec hd).2, (coeff_spec hb').2, (coeff_spec hd').2] at hpair
  rw [← hm, ← hj] at hpair
  obtain ⟨eb, ed⟩ := pair_coeffs hwidth (coeff_lt hb)
    (by simpa only [hj] using coeff_lt hb') hpair
  rw [ea, ec, blockCoeff_inj hb hb' eb, blockCoeff_inj hd hd' ed]

/-- There are at most `N` unordered mixed-width representations of `N`. -/
theorem mixed_upper_sharp (N : ℕ) : (mixedSet N).card ≤ N := by
  let K := Nat.sqrt (N / 2)
  -- The width gap bounds the second code by 2 * K, while c ≤ d bounds the first.
  let box := Finset.range (N / (2 * K)) ×ˢ Finset.range (2 * K)
  have hinj : (mixedSet N).card ≤ box.card := by
    apply Finset.card_le_card_of_injOn mixedCode _ mixedCode_inj
    rintro ⟨a, b, c, d⟩ hmem
    obtain ⟨ha, hb, hc, hd, hab, _, hcd, hs, hjm⟩ := mixed_of_mem hmem
    have hwidth := width_lt_of_length_lt hb hd hjm
    have hlow := smaller_scale_bound hd hwidth
    have hj : (2 : ℕ) ^ blockWidth b ≤ K := Nat.le_sqrt'.2 <|
      (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    have hK : 0 < K := (Nat.two_pow_pos _).trans_le hj
    have ha_lt := (coeff_lt ha).trans_le (Nat.pow_le_pow_right (by decide) (width_mono hab))
    have hc_product : blockCoeff c * (blockCoeff c + 1) ≤ c := by
      calc
        _ ≤ blockCoeff c * (2 ^ blockWidth c + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_succ (coeff_lt hc).le)
        _ = c := (coeff_spec hc).2.symm
    have hrect : (blockCoeff c + 1) * (2 * K) ≤ N := by
      by_cases hx : blockCoeff c < K
      · have hmul := Nat.mul_le_mul_right (2 * K) (Nat.succ_le_of_lt hx)
        have hsqrt : K ^ 2 ≤ N / 2 := Nat.sqrt_le' _
        have hsqrt_mul := (Nat.le_div_iff_mul_le (by decide)).1 hsqrt
        nlinarith only [hmul, hsqrt_mul]
      · have hmul := Nat.mul_le_mul_left (blockCoeff c + 1)
          (show 2 * K ≤ 2 * blockCoeff c by omega)
        nlinarith only [hmul, hc_product, hcd, hs]
    have hc_lt : blockCoeff c < N / (2 * K) :=
      (Nat.le_div_iff_mul_le (by omega)).2 hrect
    change mixedCode (a, b, c, d) ∈ box
    simp only [box, Finset.mem_product, Finset.mem_range, mixedCode]
    exact ⟨hc_lt, by omega⟩
  calc
    (mixedSet N).card ≤ box.card := hinj
    _ = (N / (2 * K)) * (2 * K) := by simp [box]
    _ ≤ N := by simpa only [Nat.mul_comm (N / (2 * K))] using Nat.mul_div_le N (2 * K)

/-- The advertised bound follows from the sharper rectangle estimate. -/
theorem mixed_upper (N : ℕ) : (mixedSet N).card ≤ 4 * N :=
  (mixed_upper_sharp N).trans (by omega)

private def mixedCoordinates (v : ℕ × ℕ × ℕ × ℕ) : Fin 4 → ℕ :=
  ![v.1, v.2.1, v.2.2.1, v.2.2.2]

/-- The permutations of the sorted tuples, with repeated outputs counted once. -/
noncomputable def mixedOrdered (N : ℕ) : Finset (Fin 4 → ℕ) := by
  classical
  exact (mixedSet N ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4)))).image
    (fun p => mixedCoordinates p.1 ∘ p.2)

/-- Every sorted tuple appears, and each contributes at most 24 ordered tuples. -/
theorem mixed_order (N : ℕ) :
    (mixedSet N).card ≤ (mixedOrdered N).card ∧
      (mixedOrdered N).card ≤ 24 * (mixedSet N).card := by
  classical
  constructor
  · apply Finset.card_le_card_of_injOn mixedCoordinates
    · intro v hv
      refine Finset.mem_image.mpr ⟨(v, Equiv.refl (Fin 4)), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩
    · intro v _ w _ h
      exact Prod.ext (congrFun h 0)
        (Prod.ext (congrFun h 1) (Prod.ext (congrFun h 2) (congrFun h 3)))
  · calc
      (mixedOrdered N).card ≤
          (mixedSet N ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4)))).card :=
        Finset.card_image_le
      _ = 24 * (mixedSet N).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        exact Nat.mul_comm _ _

/-- Pointwise bounds for the ordered and unordered counts above the construction threshold. -/
theorem mixed_bounds (N : ℕ) (hN : 2 ^ 36 ≤ N) :
    (N ≤ 2 ^ 31 * (mixedOrdered N).card ∧ (mixedOrdered N).card ≤ 24 * N) ∧
      (N ≤ 2 ^ 31 * (mixedSet N).card ∧ (mixedSet N).card ≤ N) := by
  obtain ⟨hle, h24⟩ := mixed_order N
  have hlower := mixed_lower N hN
  have hupper := mixed_upper_sharp N
  exact ⟨⟨hlower.trans (Nat.mul_le_mul_left _ hle),
    h24.trans (Nat.mul_le_mul_left _ hupper)⟩, hlower, hupper⟩

end BinarySquares

namespace BinarySquares
open scoped Classical

/-- Canonical binary words are read with the most significant bit first. -/
theorem review_word (n : ℕ) :
    Positive n ↔ ∃ t : List ℕ, (Nat.digits 2 n).reverse = (1 :: t) ++ (1 :: t) := by
  rw [positive_iff_digits]
  constructor
  · rintro ⟨hn, x, hx⟩
    have hz : x ≠ 0 := by
      rintro rfl
      exact hn.ne' (Nat.digits_eq_nil_iff_eq_zero.mp (by simpa using hx))
    have hd : Nat.digits 2 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hz
    have h1 : (Nat.digits 2 x).getLast hd = 1 := by
      have hnz := Nat.getLast_digit_ne_zero 2 hz
      have hu := Nat.digits_lt_base (by decide : 1 < (2 : ℕ)) (List.getLast_mem hd)
      omega
    refine ⟨(Nat.digits 2 x).reverse.tail, ?_⟩
    have hp : (Nat.digits 2 x).reverse ≠ [] := by simpa using hd
    have heq := List.cons_head_tail hp
    rw [List.head_reverse, h1] at heq
    rw [hx, List.reverse_append, heq]
  · rintro ⟨t, ht⟩
    have h : Nat.digits 2 n = (1 :: t).reverse ++ (1 :: t).reverse := by
      simpa only [List.reverse_reverse, List.reverse_append] using congrArg List.reverse ht
    have hblock : Nat.digits 2 (Nat.ofDigits 2 (1 :: t).reverse) = (1 :: t).reverse := by
      apply Nat.digits_ofDigits 2 (by decide)
      · intro l hl
        apply Nat.digits_lt_base (by decide : 1 < (2 : ℕ)) (m := n)
        rw [h]
        exact List.mem_append_left _ hl
      · intro _
        simp
    have hn : n ≠ 0 := by rintro rfl; simp at ht
    exact ⟨Nat.pos_of_ne_zero hn, Nat.ofDigits 2 (1 :: t).reverse, by rw [hblock, h]⟩

/-- A binary square with the zero convention of both count sequences. -/
def LiteralSquare (n : ℕ) : Prop :=
  n = 0 ∨ ∃ t : List ℕ, (Nat.digits 2 n).reverse = (1 :: t) ++ (1 :: t)

/-- Multiplicity of the longest block, including all four positions for the all-zero tuple. -/
def longestCount (f : Fin 4 → ℕ) : ℕ :=
  let w (i : Fin 4) := (Nat.digits 2 (f i)).length / 2
  (Finset.univ.filter fun i => ∀ j, w j ≤ w i).card

/-- Direct test for the ordered count after removing all triples of longest widths. -/
def LiteralMixed (N : ℕ) (f : Fin 4 → ℕ) : Prop :=
  (∀ i, LiteralSquare (f i)) ∧ (∑ i, f i) = N ∧ longestCount f ≤ 2

/-- On a sorted tuple at most two longest entries means a strict gap at the second. -/
theorem review_longest {f : Fin 4 → ℕ} (hf : Monotone f) :
    longestCount f ≤ 2 ↔
      (Nat.digits 2 (f 1)).length / 2 < (Nat.digits 2 (f 3)).length / 2 := by
  let w := blockWidth ∘ f
  have h : Monotone w := width_mono.comp hf
  have he : longestCount f = (Finset.univ.filter fun i => ¬ w i < w 3).card := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    change (∀ j, w j ≤ w i) ↔ ¬ w i < w 3
    rw [not_lt]
    exact ⟨fun H => H 3, fun H j => (h (show j ≤ 3 by omega)).trans H⟩
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => w i < w 3)
  rw [Finset.card_univ, Fintype.card_fin, ← he] at hc
  change longestCount f ≤ 2 ↔ w 1 < w 3
  rw [← Tuple.lt_card_lt_iff_apply_lt_of_monotone h]
  change longestCount f ≤ 2 ↔ 1 < (Finset.univ.filter fun i => w i < w 3).card
  omega

/-- The sorted set agrees exactly with the independent digit and multiplicity tests. -/
theorem review_unordered_iff (N : ℕ) (f : Fin 4 → ℕ) :
    (f 0, f 1, f 2, f 3) ∈ mixedSet N ↔ Monotone f ∧ LiteralMixed N f := by
  have lit (n : ℕ) : LiteralSquare n ↔ n = 0 ∨ Positive n := by
    rw [review_word]
    rfl
  rw [mixedSet, Finset.mem_filter]
  simp only [Finset.mem_product, Finset.mem_range_succ_iff, Mixed, LiteralMixed,
    Fin.sum_univ_four, lit]
  constructor
  · rintro ⟨_, ha, hb, hc, hd, hab, hbc, hcd, hs, hgap⟩
    have hf : Monotone f := by
      apply Fin.monotone_iff_le_succ.mpr
      exact Fin.forall_fin_succ.mpr ⟨hab, Fin.forall_fin_two.mpr ⟨hbc, hcd⟩⟩
    refine ⟨hf, ?_, hs, (review_longest hf).mpr (width_lt_of_length_lt hb hd hgap)⟩
    exact Fin.forall_fin_succ.mpr ⟨ha, Fin.forall_fin_succ.mpr ⟨hb,
      Fin.forall_fin_two.mpr ⟨hc, hd⟩⟩⟩
  · rintro ⟨hf, hw, hs, hm⟩
    have hgap := (review_longest hf).mp hm
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, hw 0, hw 1, hw 2, hw 3,
      hf (by decide), hf (by decide), hf (by decide), hs, ?_⟩
    rw [digits_length_eq (hw 1), digits_length_eq (hw 3)]
    exact Nat.mul_lt_mul_of_pos_left hgap (by decide)

/-- Permuting indices preserves values, sum and number of longest positions. -/
theorem review_perm (N : ℕ) (f : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    LiteralMixed N (f ∘ σ) ↔ LiteralMixed N f := by
  have he : longestCount (f ∘ σ) = longestCount f := by
    apply Finset.card_equiv σ
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    exact (σ.surjective.forall (p := fun j =>
      (Nat.digits 2 (f j)).length / 2 ≤ (Nat.digits 2 (f (σ i))).length / 2)).symm
  unfold LiteralMixed
  rw [he, show (∑ i, (f ∘ σ) i) = ∑ i, f i from Equiv.sum_comp σ f]
  exact and_congr (σ.surjective.forall (p := fun i => LiteralSquare (f i))).symm Iff.rfl

/-- Unpacking and repacking four coordinates preserves the whole function. -/
private theorem review_unpack (f : Fin 4 → ℕ) :
    mixedCoordinates (f 0, f 1, f 2, f 3) = f := by
  apply funext
  exact Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl,
    Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩⟩

/-- Sorting and undoing the permutation gives every ordered tuple, even with ties. -/
theorem review_ordered_iff (N : ℕ) (f : Fin 4 → ℕ) :
    f ∈ mixedOrdered N ↔ LiteralMixed N f := by
  rw [mixedOrdered, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨a, b, c, d⟩, σ⟩, h, rfl⟩
    apply (review_perm N (mixedCoordinates (a, b, c, d)) σ).mpr
    exact ((review_unordered_iff N _).mp (Finset.mem_product.mp h).1).2
  · intro hf
    let σ := Tuple.sort f
    let g := f ∘ σ
    have hg := (review_unordered_iff N g).mpr
      ⟨Tuple.monotone_sort f, (review_perm N f σ).mpr hf⟩
    refine ⟨((g 0, g 1, g 2, g 3), σ.symm), Finset.mem_product.mpr ⟨hg, Finset.mem_univ _⟩, ?_⟩
    change mixedCoordinates (g 0, g 1, g 2, g 3) ∘ σ.symm = f
    rw [review_unpack]
    funext i
    simp [g]

/-- Both cardinalities are exactly the full counts less the three-or-four longest ties. -/
theorem review_counts (N : ℕ) :
    let box := Fintype.piFinset (fun _ : Fin 4 => Finset.range (N + 1))
    let all := box.filter fun f => (∀ i, LiteralSquare (f i)) ∧ (∑ i, f i) = N
    let sorted := all.filter Monotone
    (mixedOrdered N).card = all.card - (all.filter fun f => 3 ≤ longestCount f).card ∧
      (mixedSet N).card = sorted.card - (sorted.filter fun f => 3 ≤ longestCount f).card := by
  intro box all sorted
  have diff (s : Finset (Fin 4 → ℕ)) :
      s.card - (s.filter fun f => 3 ≤ longestCount f).card =
        (s.filter fun f => longestCount f ≤ 2).card := by
    have h := Finset.card_filter_add_card_filter_not (s := s) (fun f => longestCount f ≤ 2)
    have hs : (s.filter fun f => longestCount f ≤ 2).card +
        (s.filter fun f => 3 ≤ longestCount f).card = s.card := by
      simpa only [not_le, Nat.lt_iff_add_one_le] using h
    omega
  have hall (f : Fin 4 → ℕ) : f ∈ all ↔ (∀ i, LiteralSquare (f i)) ∧ (∑ i, f i) = N := by
    rw [show all = box.filter (fun f => (∀ i, LiteralSquare (f i)) ∧ (∑ i, f i) = N) from rfl,
      Finset.mem_filter]
    refine and_iff_right_of_imp ?_
    rintro ⟨_, hs⟩
    apply Fintype.mem_piFinset.mpr
    rw [Fin.sum_univ_four] at hs
    simp only [Finset.mem_range_succ_iff]
    have ⟨h₀, h₁, h₂, h₃⟩ : f 0 ≤ N ∧ f 1 ≤ N ∧ f 2 ≤ N ∧ f 3 ≤ N := by omega
    exact Fin.forall_fin_succ.mpr ⟨h₀, Fin.forall_fin_succ.mpr ⟨h₁,
      Fin.forall_fin_two.mpr ⟨h₂, h₃⟩⟩⟩
  rw [diff, diff]
  constructor
  · apply congrArg Finset.card
    ext f
    rw [review_ordered_iff, Finset.mem_filter, hall, LiteralMixed, and_assoc]
  · let e : (Fin 4 → ℕ) ≃ ℕ × ℕ × ℕ × ℕ :=
      { toFun := fun f => (f 0, f 1, f 2, f 3)
        invFun := mixedCoordinates
        left_inv := review_unpack
        right_inv := fun _ => rfl }
    symm
    apply Finset.card_equiv e
    intro f
    change f ∈ ((all.filter Monotone).filter fun g => longestCount g ≤ 2) ↔
      (f 0, f 1, f 2, f 3) ∈ mixedSet N
    rw [Finset.mem_filter, Finset.mem_filter, hall, review_unordered_iff, LiteralMixed]
    exact ⟨fun ⟨⟨⟨hw, hs⟩, hm⟩, hc⟩ => ⟨hm, hw, hs, hc⟩,
      fun ⟨hm, hw, hs, hc⟩ => ⟨⟨⟨hw, hs⟩, hm⟩, hc⟩⟩

end BinarySquares

/-!
# Error in the line estimate for sums of four binary squares

Private proof for the counting question after Conjecture 14, MFCS 2018 p. 18:13.
We count ordered positive representations with at most two longest blocks,
up to an arbitrary block width. Equal summands are allowed.
Fix the widths of four positive summands and the coefficient of one shortest block.
For a fixed carry, the remaining coefficients lie on a line. The integer
points are an arithmetic progression in an interval, with count error
at most one. Bound the number of carries, then sum over shortest blocks
and widths using geometric series. Each pattern has at most 24 placements.

Research directed by Baris Ari, BarisLabs. OpenAI Codex agents developed
and formalised this argument.
-/

/-!
## Counting a residue class in a real interval

Bézout gives one solution and Euclid's lemma identifies the spacing.
After scaling by this spacing, open and closed integer intervals bound the count.
-/

namespace BinarySquares.Line

/-- The cardinalities for the two extreme endpoint conventions differ from length by at most one. -/
private theorem interval_card_error (L U : ℝ) (n : ℕ)
    (hl : (Finset.Ioo ⌊L⌋ ⌈U⌉).card ≤ n)
    (hu : n ≤ (Finset.Icc ⌈L⌉ ⌊U⌋).card) :
    |(n : ℝ) - max 0 (U - L)| ≤ 1 := by
  have castNat (x : ℤ) : (x.toNat : ℝ) = max (x : ℝ) 0 := by
    rw [← Int.cast_natCast, Int.ofNat_toNat, Int.cast_max, Int.cast_zero]
  rw [Int.card_Ioo] at hl
  rw [Int.card_Icc] at hu
  have hl' : ((⌈U⌉ - ⌊L⌋ - 1 : ℤ).toNat : ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n : ℝ) ≤ ((⌊U⌋ + 1 - ⌈L⌉ : ℤ).toNat : ℝ) := by exact_mod_cast hu
  rw [castNat] at hl' hu'
  push_cast at hl' hu'
  have h₁ : max 0 (U - L) ≤ (n : ℝ) + 1 := by
    apply max_le
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · have h := (le_max_left _ _).trans hl'
      linarith [Int.le_ceil U, Int.floor_le L]
  have h₂ : (n : ℝ) ≤ max 0 (U - L) + 1 := by
    refine hu'.trans (max_le ?_ ?_)
    · linarith [Int.floor_le U, Int.le_ceil L, le_max_right 0 (U - L)]
    · linarith [le_max_left 0 (U - L)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The count in any real interval differs by at most one from length times residue density. -/
theorem ap_error (a b f : ℤ) (ha : 0 < a) (L U : ℝ) (s : Finset ℤ)
    (inside : ∀ u : ℤ, L < (u : ℝ) → (u : ℝ) < U → a ∣ f - b * u → u ∈ s)
    (outside : ∀ u ∈ s, L ≤ (u : ℝ) ∧ (u : ℝ) ≤ U ∧ a ∣ f - b * u) :
    |(s.card : ℝ) -
      (if (Int.gcd a b : ℤ) ∣ f then (Int.gcd a b : ℝ) / (a : ℝ) * max 0 (U - L)
       else 0)| ≤ 1 := by
  by_cases hf : (Int.gcd a b : ℤ) ∣ f
  · rw [ite_eq_left hf]
    let g : ℤ := Int.gcd a b
    have hgN := Int.gcd_pos_of_ne_zero_left b ha.ne'
    have hg : 0 < g := by unfold g; exact_mod_cast hgN
    obtain ⟨d, q, hcoprime, ha', hb'⟩ := Int.exists_gcd_one hgN
    change a = d * g at ha'
    change b = q * g at hb'
    have hd : 0 < d := (mul_pos_iff_of_pos_right hg).mp (ha' ▸ ha)
    obtain ⟨t, ht⟩ := hf
    let v := Int.gcdB a b * t
    have hbase : a ∣ f - b * v := by
      refine ⟨Int.gcdA a b * t, ?_⟩
      dsimp [v]
      rw [ht, Int.gcd_eq_gcd_ab]
      ring
    have hstep (x : ℤ) : a ∣ b * x ↔ d ∣ x := by
      rw [ha', hb', mul_right_comm q g x, Int.mul_dvd_mul_iff_right hg.ne']
      exact ⟨fun h => Int.dvd_of_dvd_mul_right_of_gcd_one h hcoprime,
        fun h => dvd_mul_of_dvd_right h q⟩
    have hclass (u : ℤ) : a ∣ f - b * u ↔ ∃ k : ℤ, v + d * k = u := by
      have hsum : a ∣ (f - b * u) + b * (u - v) := by
        rwa [show (f - b * u) + b * (u - v) = f - b * v by ring]
      rw [Int.dvd_iff_dvd_of_dvd_add hsum, hstep]
      exact exists_congr fun k => by rw [sub_eq_iff_eq_add', eq_comm]
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    let l := (L - (v : ℝ)) / (d : ℝ)
    let r := (U - (v : ℝ)) / (d : ℝ)
    let param : ℤ ↪ ℤ := ⟨fun k => v + d * k,
      fun _ _ h => mul_left_cancel₀ hd.ne' (add_left_cancel h)⟩
    have hparam (k : ℤ) : (param k : ℝ) = (v : ℝ) + (d : ℝ) * (k : ℝ) := by
      change ((v + d * k : ℤ) : ℝ) = _
      push_cast
      rfl
    have hlo : (Finset.Ioo ⌊l⌋ ⌈r⌉).map param ⊆ s := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
      simp only [Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil] at hk
      obtain ⟨hkL, hkU⟩ := hk
      dsimp [l, r] at hkL hkU
      rw [div_lt_iff₀ hdR] at hkL
      rw [lt_div_iff₀ hdR] at hkU
      exact inside _ (by rw [hparam]; linarith) (by rw [hparam]; linarith)
        ((hclass _).mpr ⟨k, rfl⟩)
    have hhi : s ⊆ (Finset.Icc ⌈l⌉ ⌊r⌋).map param := by
      intro u hu
      obtain ⟨huL, huU, huD⟩ := outside u hu
      obtain ⟨k, rfl⟩ := (hclass u).mp huD
      change L ≤ (param k : ℝ) at huL
      change (param k : ℝ) ≤ U at huU
      rw [hparam] at huL huU
      refine Finset.mem_map.mpr ⟨k, ?_, rfl⟩
      simp only [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      dsimp [l, r]
      rw [div_le_iff₀ hdR, le_div_iff₀ hdR]
      exact ⟨by linarith, by linarith⟩
    have hcount := interval_card_error l r s.card
      (by simpa only [Finset.card_map] using Finset.card_le_card hlo)
      (by simpa only [Finset.card_map] using Finset.card_le_card hhi)
    have hscale : max 0 (r - l) = (Int.gcd a b : ℝ) / (a : ℝ) * max 0 (U - L) := by
      have hsub : r - l = (U - L) / (d : ℝ) := by dsimp [r, l]; ring
      rw [hsub, ← zero_div (d : ℝ), max_div_div_right hdR.le]
      have haR : (a : ℝ) = (d : ℝ) * (Int.gcd a b : ℝ) := by exact_mod_cast ha'
      have hgR : (0 : ℝ) < (Int.gcd a b : ℝ) := by exact_mod_cast hgN
      rw [haR, zero_div]
      field_simp
    rwa [hscale] at hcount
  · have hs : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨_, _, huD⟩ := outside u hu
      exact hf (by
        have h₁ := (Int.gcd_dvd_left a b).trans huD
        have h₂ := dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) u
        simpa only [sub_add_cancel] using dvd_add h₁ h₂)
    simp [ite_eq_right hf, hs]

/-- Real middle coordinates allowed by a fixed carry and three half-open coefficient ranges. -/
def feasible (D I J a b n t : ℤ) : Set ℝ :=
  {u | ∃ x z : ℝ,
    (D : ℝ) ≤ 2 * x ∧ x < D ∧ (I : ℝ) ≤ 2 * u ∧ u < I ∧ (J : ℝ) ≤ 2 * z ∧ z < J ∧
    x + u + z = (↑(n - J * t) : ℝ) ∧
    (a : ℝ) * x + (b : ℝ) * u = (↑(t - (n - J * t)) : ℝ)}

/-- Feasible interval length times the density of the integral congruence class. -/
noncomputable def lineTerm (D I J a b n t : ℤ) : ℝ := by
  classical
  let s := feasible D I J a b n t
  exact if (Int.gcd a b : ℤ) ∣ t - (n - J * t) ∧ s.Nonempty then
    (Int.gcd a b : ℝ) / (a : ℝ) * max 0 (sSup s - sInf s)
  else 0

/-- Integer triples belonging to a single carry. -/
def onLine (D I J a b n t : ℤ) (p : ℤ × ℤ × ℤ) : Prop :=
  let (x, u, z) := p
  D ≤ 2 * x ∧ x < D ∧ I ≤ 2 * u ∧ u < I ∧ J ≤ 2 * z ∧ z < J ∧
    x + u + z = n - J * t ∧ a * x + b * u = t - (n - J * t)

/-- A convex combination preserves each half-open coefficient range. -/
private theorem blend_bounds {K x y c d : ℝ}
    (hx : K ≤ 2 * x) (hx' : x < K) (hy : K ≤ 2 * y) (hy' : y < K)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) :
    K ≤ 2 * (c * x + d * y) ∧ c * x + d * y < K := by
  have xRange : x ∈ Set.Ico (K / 2) K := ⟨by linarith only [hx], hx'⟩
  have yRange : y ∈ Set.Ico (K / 2) K := ⟨by linarith only [hy], hy'⟩
  obtain ⟨hlo, hhi⟩ := convex_Ico (𝕜 := ℝ) (K / 2) K xRange yRange hc hd hcd
  simp only [smul_eq_mul] at hlo hhi
  exact ⟨by linarith only [hlo], hhi⟩

/-- Every point between two feasible parameters has interpolated witnesses. -/
private theorem feasible_convex (D I J a b n t : ℤ) :
    Convex ℝ (feasible D I J a b n t) := by
  intro u hu v hv c d hc hd hcd
  obtain ⟨x, z, hxlo, hxhi, hilo, hihi, hzlo, hzhi, hs, hf⟩ := hu
  obtain ⟨y, w, hylo, hyhi, hjlo, hjhi, hwlo, hwhi, hs', hf'⟩ := hv
  obtain ⟨hxlo', hxhi'⟩ := blend_bounds hxlo hxhi hylo hyhi hc hd hcd
  obtain ⟨hulo, huhi⟩ := blend_bounds hilo hihi hjlo hjhi hc hd hcd
  obtain ⟨hzlo', hzhi'⟩ := blend_bounds hzlo hzhi hwlo hwhi hc hd hcd
  refine ⟨c * x + d * y, c * z + d * w, hxlo', hxhi', hulo, huhi, hzlo', hzhi', ?_, ?_⟩
  · simp only [smul_eq_mul]
    linear_combination c * hs + d * hs' + (↑(n - J * t) : ℝ) * hcd
  · simp only [smul_eq_mul]
    linear_combination c * hf + d * hf' + (↑(t - (n - J * t)) : ℝ) * hcd

/-- The middle coordinate of an integer triple is feasible and satisfies the congruence. -/
private theorem project_line {D I J a b n t x u z : ℤ}
    (hp : onLine D I J a b n t (x, u, z)) :
    (u : ℝ) ∈ feasible D I J a b n t ∧ a ∣ t - (n - J * t) - b * u := by
  obtain ⟨hxlo, hxhi, hulo, huhi, hzlo, hzhi, hs, hf⟩ := hp
  refine ⟨⟨x, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨x, by linarith only [hf]⟩⟩
    <;> assumption_mod_cast

/-- The congruence makes the other two coordinates of a feasible parameter integral. -/
private theorem lift_line {D I J a b n t u : ℤ} (ha : 0 < a)
    (hu : (u : ℝ) ∈ feasible D I J a b n t)
    (hdiv : a ∣ t - (n - J * t) - b * u) :
    ∃ x z : ℤ, onLine D I J a b n t (x, u, z) := by
  obtain ⟨xr, zr, hxlo, hxhi, hulo, huhi, hzlo, hzhi, hs, hf⟩ := hu
  obtain ⟨x, hx⟩ := hdiv
  let z := n - J * t - x - u
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hxR : (↑(t - (n - J * t)) : ℝ) - (b : ℝ) * u = (a : ℝ) * x := by
    exact_mod_cast hx
  have hx_eq : (x : ℝ) = xr := mul_left_cancel₀ haR (by linarith only [hxR, hf])
  subst xr
  have hz_eq : (z : ℝ) = zr := by
    push_cast at hs
    push_cast [z]
    linarith only [hs]
  subst zr
  refine ⟨x, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption_mod_cast

/-- A feasible slice is counted to within one by its length divided by the congruence step. -/
theorem slice_error (D I J a b n t : ℤ) (ha : 0 < a)
    (s : Finset (ℤ × ℤ × ℤ)) (hs : ∀ p, p ∈ s ↔ onLine D I J a b n t p) :
    |(s.card : ℝ) - lineTerm D I J a b n t| ≤ 1 := by
  classical
  let F := feasible D I J a b n t
  by_cases hn : F.Nonempty
  · let middle : ℤ × ℤ × ℤ → ℤ := fun p => p.2.1
    have hb : BddBelow F ∧ BddAbove F := by
      refine ⟨⟨(I : ℝ) / 2, ?_⟩, ⟨(I : ℝ), ?_⟩⟩
      · intro u hu
        obtain ⟨_, _, _, _, h, _⟩ := hu
        linarith only [h]
      · intro u hu
        obtain ⟨_, _, _, _, _, h, _⟩ := hu
        exact h.le
    have hcard : (s.image middle).card = s.card := by
      apply Finset.card_image_of_injOn
      intro ⟨x, u, z⟩ hp ⟨y, v, w⟩ hq heq
      obtain ⟨_, _, _, _, _, _, hsp, hfp⟩ := (hs (x, u, z)).mp hp
      obtain ⟨_, _, _, _, _, _, hsq, hfq⟩ := (hs (y, v, w)).mp hq
      change u = v at heq
      subst v
      have hxy : x = y := mul_left_cancel₀ ha.ne' (by linarith only [hfp, hfq])
      subst y
      have hzw : z = w := by linarith only [hsp, hsq]
      subst w
      rfl
    rw [← hcard]
    simp only [lineTerm, show (feasible D I J a b n t).Nonempty from hn, and_true]
    apply ap_error a b (t - (n - J * t)) ha (sInf F) (sSup F) (s.image middle)
    · intro u hlo hhi hd
      obtain ⟨l, hl, hlu⟩ := exists_lt_of_csInf_lt hn hlo
      obtain ⟨r, hr, hur⟩ := exists_lt_of_lt_csSup hn hhi
      have hu : (u : ℝ) ∈ F := (feasible_convex D I J a b n t).ordConnected.out
        hl hr ⟨hlu.le, hur.le⟩
      obtain ⟨x, z, hp⟩ := lift_line ha hu hd
      exact Finset.mem_image.mpr ⟨(x, u, z), (hs (x, u, z)).mpr hp, rfl⟩
    · intro u hu
      obtain ⟨⟨x, v, z⟩, hp, hv⟩ := Finset.mem_image.mp hu
      change v = u at hv
      subst v
      obtain ⟨hF, hd⟩ := project_line ((hs (x, u, z)).mp hp)
      exact ⟨csInf_le hb.1 hF, le_csSup hb.2 hF, hd⟩
  · have hempty : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x, u, z⟩ hp
      exact hn ⟨(u : ℝ), (project_line ((hs (x, u, z)).mp hp)).1⟩
    simp [hempty, lineTerm, show ¬(feasible D I J a b n t).Nonempty from hn]

/-- Sum over the carry range. A negative residual gives an empty interval. -/
noncomputable def lineSum (D I J a b n : ℤ) : ℝ :=
  ∑ t ∈ Finset.Icc 0 n, lineTerm D I J a b n t

/-- Integer coefficients giving the residual after fixing a shortest block. -/
def triple (D I J n : ℤ) (p : ℤ × ℤ × ℤ) : Prop :=
  let (x, u, z) := p
  D ≤ 2 * x ∧ x < D ∧ I ≤ 2 * u ∧ u < I ∧ J ≤ 2 * z ∧ z < J ∧
    (D + 1) * x + (I + 1) * u + (J + 1) * z = n

/-- The carry separates the total equation into two equations defining the line. -/
private theorem triple_and_carry_iff {D I J a b n t : ℤ}
    (hd : D = (a + 1) * J) (hi : I = (b + 1) * J) (p : ℤ × ℤ × ℤ) :
    triple D I J n p ∧ (a + 1) * p.1 + (b + 1) * p.2.1 + p.2.2 = t ↔
      onLine D I J a b n t p := by
  rcases p with ⟨x, u, z⟩
  have total : (D + 1) * x + (I + 1) * u + (J + 1) * z =
      x + u + z + J * ((a + 1) * x + (b + 1) * u + z) := by rw [hd, hi]; ring
  simp only [triple, onLine, total]
  constructor
  · rintro ⟨⟨hx, hx', hu, hu', hz, hz', hn⟩, ht⟩
    rw [ht] at hn
    exact ⟨hx, hx', hu, hu', hz, hz', by linarith, by linarith⟩
  · rintro ⟨hx, hx', hu, hu', hz, hz', hs, ht⟩
    have hcarry : (a + 1) * x + (b + 1) * u + z = t := by linarith
    exact ⟨⟨hx, hx', hu, hu', hz, hz', by rw [hcarry]; linarith⟩, hcarry⟩

/-- Two feasible carries differ by at most three times the second width divided by the third. -/
private theorem carry_span {D I J a b n t t' : ℤ} (hj : 0 < J) (hji : J ≤ I) (hid : I ≤ D)
    (hd : D = (a + 1) * J) (hi : I = (b + 1) * J)
    (h : (feasible D I J a b n t).Nonempty) (h' : (feasible D I J a b n t').Nonempty) :
    (J : ℝ) * ((t' : ℝ) - t) ≤ 3 * (I : ℝ) := by
  obtain ⟨u, x, z, _, _, hu, hu', hz, hz', hs, ht⟩ := h
  obtain ⟨v, y, w, _, _, hv, hv', hw, hw', hs', ht'⟩ := h'
  have hjr : 0 < (J : ℝ) := by exact_mod_cast hj
  have hjir : (J : ℝ) ≤ I := by exact_mod_cast hji
  have hidr : (I : ℝ) ≤ D := by exact_mod_cast hid
  have hdr : (D : ℝ) = ((a : ℝ) + 1) * J := by exact_mod_cast hd
  have hir : (I : ℝ) = ((b : ℝ) + 1) * J := by exact_mod_cast hi
  push_cast at hs ht hs' ht'
  have hdiff : ((D : ℝ) + 1) * (x - y) =
      ((I : ℝ) + 1) * (v - u) + ((J : ℝ) + 1) * (w - z) := by
    rw [hdr, hir]
    linear_combination ((J : ℝ) + 1) * (hs - hs') + (J : ℝ) * (ht - ht')
  have hu_bound : ((I : ℝ) + 1) * (v - u) ≤ ((D : ℝ) + 1) * I :=
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hz_bound : ((J : ℝ) + 1) * (w - z) ≤ ((D : ℝ) + 1) * I :=
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hx_bound : x - y ≤ 2 * (I : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (D : ℝ) + 1 by linarith)
    rw [hdiff, two_mul, mul_add]
    exact add_le_add hu_bound hz_bound
  linarith

/-- The number of feasible carries is bounded by the span of its two extreme elements. -/
private theorem carry_card {D I J a b n : ℤ} (hj : 0 < J) (hji : J ≤ I) (hid : I ≤ D)
    (hd : D = (a + 1) * J) (hi : I = (b + 1) * J) (carries : Finset ℤ)
    (hcarries : ∀ t ∈ carries, (feasible D I J a b n t).Nonempty) :
    (carries.card : ℝ) * (J : ℝ) ≤ 4 * (I : ℝ) := by
  have hjr : 0 < (J : ℝ) := by exact_mod_cast hj
  have hjir : (J : ℝ) ≤ I := by exact_mod_cast hji
  by_cases he : carries.Nonempty
  · let lo := carries.min' he
    let hi' := carries.max' he
    have hlo : lo ∈ carries := Finset.min'_mem _ _
    have hhi : hi' ∈ carries := Finset.max'_mem _ _
    have hspan := carry_span hj hji hid hd hi (hcarries lo hlo) (hcarries hi' hhi)
    have hsub : carries ⊆ Finset.Icc lo hi' := fun t ht =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ ht, Finset.le_max' _ _ ht⟩
    have hcard : (carries.card : ℤ) ≤ hi' + 1 - lo := by
      rw [← Int.card_Icc_of_le (a := lo) (b := hi') (by
        have := Finset.min'_le_max' carries he
        omega)]
      exact_mod_cast Finset.card_le_card hsub
    have hcardr : (carries.card : ℝ) ≤ (hi' : ℝ) + 1 - (lo : ℝ) := by exact_mod_cast hcard
    calc
      (carries.card : ℝ) * (J : ℝ) ≤ ((hi' : ℝ) + 1 - (lo : ℝ)) * (J : ℝ) :=
        mul_le_mul_of_nonneg_right hcardr hjr.le
      _ = (J : ℝ) * ((hi' : ℝ) - lo) + J := by ring
      _ ≤ 4 * (I : ℝ) := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp
    linarith

/-- Summing the error over a fixed shortest coefficient costs at most four width ratios. -/
theorem mass_error (D I J a b n : ℤ) (ha : 0 < a) (hj : 0 < J)
    (hji : J ≤ I) (hid : I ≤ D) (hd : D = (a + 1) * J) (hi : I = (b + 1) * J)
    (s : Finset (ℤ × ℤ × ℤ)) (hs : ∀ p, p ∈ s ↔ triple D I J n p) :
    |(s.card : ℝ) - lineSum D I J a b n| * (J : ℝ) ≤ 4 * (I : ℝ) := by
  classical
  let carry := fun p : ℤ × ℤ × ℤ => (a + 1) * p.1 + (b + 1) * p.2.1 + p.2.2
  let fibers := fun t => s.filter (fun p => carry p = t)
  let carries := (Finset.Icc 0 n).filter fun t => (feasible D I J a b n t).Nonempty
  have hmem (t : ℤ) (p : ℤ × ℤ × ℤ) : p ∈ fibers t ↔ onLine D I J a b n t p := by
    rw [Finset.mem_filter, hs]
    exact triple_and_carry_iff hd hi p
  have hmaps : ∀ p ∈ s, carry p ∈ carries := by
    rintro ⟨x, u, z⟩ hp
    have hl := (hmem (carry (x, u, z)) (x, u, z)).mp (Finset.mem_filter.mpr ⟨hp, rfl⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ⟨u, (project_line hl).1⟩⟩
    rcases hl with ⟨hx, _, hu, _, hz, _, hsum, _⟩
    have hb : 0 ≤ b + 1 := nonneg_of_mul_nonneg_left (by rw [← hi]; omega) hj
    have hx0 : 0 ≤ x := by omega
    have hu0 : 0 ≤ u := by omega
    have hz0 : 0 ≤ z := by omega
    have ht0 : 0 ≤ carry (x, u, z) := by dsimp [carry]; positivity
    have hjt : carry (x, u, z) ≤ J * carry (x, u, z) := by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ J by omega) ht0
    exact ⟨ht0, by omega⟩
  have hcount : (s.card : ℝ) = ∑ t ∈ carries, ((fibers t).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
  have hsum : lineSum D I J a b n = ∑ t ∈ carries, lineTerm D I J a b n t := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht ht' => ?_
    have he : ¬ (feasible D I J a b n t).Nonempty := fun h =>
      ht' (Finset.mem_filter.mpr ⟨ht, h⟩)
    simp [lineTerm, he]
  have herr : |(s.card : ℝ) - lineSum D I J a b n| ≤ (carries.card : ℝ) := by
    rw [hcount, hsum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ t ∈ carries, |((fibers t).card : ℝ) - lineTerm D I J a b n t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ carries, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => slice_error D I J a b n t ha (fibers t) (hmem t)
      _ = (carries.card : ℝ) := by simp
  have hjr : 0 ≤ (J : ℝ) := by exact_mod_cast hj.le
  exact (mul_le_mul_of_nonneg_right herr hjr).trans
    (carry_card hj hji hid hd hi carries fun _ ht => (Finset.mem_filter.mp ht).2)

/-- Finite box of solutions to the residual equation. -/
noncomputable def tripleSet (D I J n : ℤ) : Finset (ℤ × ℤ × ℤ) := by
  classical
  exact ((Finset.Ico 0 D) ×ˢ (Finset.Ico 0 I) ×ˢ (Finset.Ico 0 J)).filter (triple D I J n)

/-- The defining bounds put all three integer coefficients in the enumeration box. -/
private theorem mem_tripleSet_iff {D I J n : ℤ}
    (p : ℤ × ℤ × ℤ) : p ∈ tripleSet D I J n ↔ triple D I J n p := by
  rcases p with ⟨x, u, z⟩
  simp only [tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, triple]
  omega

/-- Exact representation count for one ordered assignment of block widths. -/
noncomputable def patternCount (N : ℤ) (m i j l : ℕ) : ℕ :=
  ∑ w ∈ Finset.Ico ((2 : ℤ) ^ (l - 1)) (2 ^ l),
    (tripleSet (2 ^ m) (2 ^ i) (2 ^ j) (N - (2 ^ l + 1) * w)).card

/-- Sum of the line estimates over the coefficient of a distinguished shortest block. -/
noncomputable def patternTerm (N : ℤ) (m i j l : ℕ) : ℝ :=
  ∑ w ∈ Finset.Ico ((2 : ℤ) ^ (l - 1)) (2 ^ l),
    lineSum (2 ^ m) (2 ^ i) (2 ^ j) (2 ^ (m - j) - 1) (2 ^ (i - j) - 1)
      (N - (2 ^ l + 1) * w)

/-- Summing over the shortest coefficient gives the error for one width pattern. -/
theorem pattern_error (N : ℤ) (m i j l : ℕ) (hl : 1 ≤ l) (hlj : l ≤ j)
    (hji : j ≤ i) (him : i ≤ m) (hjm : j < m) :
    |(patternCount N m i j l : ℝ) - patternTerm N m i j l| * 2 ^ j ≤
      2 * 2 ^ l * 2 ^ i := by
  let W := Finset.Ico ((2 : ℤ) ^ (l - 1)) (2 ^ l)
  let err : ℤ → ℝ := fun w =>
    ((tripleSet (2 ^ m) (2 ^ i) (2 ^ j) (N - (2 ^ l + 1) * w)).card : ℝ) -
      lineSum (2 ^ m) (2 ^ i) (2 ^ j) (2 ^ (m - j) - 1) (2 ^ (i - j) - 1)
        (N - (2 ^ l + 1) * w)
  have hpow (e f : ℕ) (h : e ≤ f) : (2 : ℤ) ^ e ≤ 2 ^ f :=
    pow_le_pow_right₀ (by decide) h
  have hscale (e : ℕ) (h : j ≤ e) : (2 : ℤ) ^ e = (2 ^ (e - j) - 1 + 1) * 2 ^ j := by
    rw [sub_add_cancel, ← pow_add, Nat.sub_add_cancel h]
  have hJ : 0 < (2 : ℤ) ^ j :=
    zero_lt_one.trans (one_lt_pow₀ (by decide) (Nat.ne_of_gt (hl.trans hlj)))
  have ha : 0 < (2 : ℤ) ^ (m - j) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by decide) (Nat.sub_ne_zero_of_lt hjm))
  have herror (w : ℤ) : |err w| * (2 : ℝ) ^ j ≤ 4 * (2 : ℝ) ^ i := by
    simpa only [Int.cast_pow, Int.cast_ofNat, err] using
      mass_error (2 ^ m) (2 ^ i) (2 ^ j) (2 ^ (m - j) - 1) (2 ^ (i - j) - 1)
        (N - (2 ^ l + 1) * w) ha hJ (hpow j i hji) (hpow i m him)
        (hscale m hjm.le) (hscale i hji) _ mem_tripleSet_iff
  have hhalf : (2 : ℤ) ^ l = 2 ^ (l - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_add, pow_one]
  have hcard : (W.card : ℝ) * 2 = (2 : ℝ) ^ l := by
    suffices (W.card : ℤ) * 2 = (2 : ℤ) ^ l by exact_mod_cast this
    dsimp only [W]
    rw [Int.card_Ico_of_le _ _ (hpow (l - 1) l (Nat.sub_le _ _)), hhalf]
    ring
  have hdiff : (patternCount N m i j l : ℝ) - patternTerm N m i j l =
      ∑ w ∈ W, err w := by
    simp only [patternCount, patternTerm, Nat.cast_sum, err, W, Finset.sum_sub_distrib]
  rw [hdiff]
  calc
    |∑ w ∈ W, err w| * (2 : ℝ) ^ j ≤ (∑ w ∈ W, |err w|) * (2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg (by norm_num) _)
    _ = ∑ w ∈ W, |err w| * (2 : ℝ) ^ j := Finset.sum_mul _ _ _
    _ ≤ ∑ _w ∈ W, 4 * (2 : ℝ) ^ i := Finset.sum_le_sum fun w _ => herror w
    _ = 2 * 2 ^ l * 2 ^ i := by
      rw [Finset.sum_const, nsmul_eq_mul]
      linear_combination 2 * (2 : ℝ) ^ i * hcard

/-!
## Summing the weighted errors over width patterns

The shortest width gives a geometric sum that cancels the denominator.
The next width contributes a factor at most `m`. The other sums are geometric.
-/

/-- The weighted total over the sorted positive widths with at most two largest blocks. -/
noncomputable def weighted (M : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ i ∈ Finset.Icc 1 m,
    ∑ j ∈ Finset.Icc 1 (min i (m - 1)), ∑ l ∈ Finset.Icc 1 j,
      (W m i j l : ℝ) * F m i j l

/-- Sum a nonnegative multiple of powers of two over the positive widths. -/
private theorem width_sum_le (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ k ∈ Finset.Icc 1 n, c * 2 ^ k) ≤ c * (2 * 2 ^ n) := by
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      exact fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    _ ≤ 2 * 2 ^ n := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), pow_succ',
        show (2 : ℝ) - 1 = 1 by norm_num, div_one]
      exact sub_le_self _ zero_le_one

/-- Weights up to 24 give a total error bounded by `384 * M * 2 ^ M`. -/
theorem weighted_error (N : ℤ) (M : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hW : ∀ m i j l, W m i j l ≤ 24) :
    |weighted M W (fun m i j l => (patternCount N m i j l : ℝ)) -
      weighted M W (patternTerm N)| ≤ 384 * (M : ℝ) * 2 ^ M := by
  let delta (m i j l : ℕ) :=
    (W m i j l : ℝ) * ((patternCount N m i j l : ℝ) - patternTerm N m i j l)
  have hshort (m i j : ℕ) (hji : j ≤ i) (him : i ≤ m) (hjm : j < m) :
      |∑ l ∈ Finset.Icc 1 j, delta m i j l| ≤ 96 * 2 ^ i := by
    have hj : 0 < (2 : ℝ) ^ j := by positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ l ∈ Finset.Icc 1 j, (48 * 2 ^ i / 2 ^ j : ℝ) * 2 ^ l := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨hl, hlj⟩ := Finset.mem_Icc.mp hl
        have e := (le_div_iff₀ hj).mpr (pattern_error N m i j l hl hlj hji him hjm)
        have hw : (W m i j l : ℝ) ≤ 24 := by exact_mod_cast hW m i j l
        dsimp [delta]
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          _ ≤ 24 * |(patternCount N m i j l : ℝ) - patternTerm N m i j l| :=
            mul_le_mul_of_nonneg_right hw (abs_nonneg _)
          _ ≤ 24 * (2 * 2 ^ l * 2 ^ i / 2 ^ j) := mul_le_mul_of_nonneg_left e (by norm_num)
          _ = _ := by ring
      _ ≤ (48 * 2 ^ i / 2 ^ j : ℝ) * (2 * 2 ^ j) := width_sum_le j _ (by positivity)
      _ = _ := by field_simp; norm_num
  have hthird (m i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
      |∑ j ∈ Finset.Icc 1 (min i (m - 1)), ∑ l ∈ Finset.Icc 1 j, delta m i j l| ≤
        96 * (m : ℝ) * 2 ^ i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.Icc 1 (min i (m - 1)), (96 * 2 ^ i : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjmax := (Finset.mem_Icc.mp hj).2
        have hjm := hjmax.trans (min_le_right i (m - 1))
        exact hshort m i j (hjmax.trans (min_le_left i (m - 1))) him (by omega)
      _ = (min i (m - 1) : ℕ) * (96 * (2 : ℝ) ^ i) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (96 * 2 ^ i) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (min_le_left i (m - 1)).trans him)
          (by positivity)
      _ = _ := by ring
  have hsecond (m : ℕ) :
      |∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (min i (m - 1)),
        ∑ l ∈ Finset.Icc 1 j, delta m i j l| ≤ 192 * (m : ℝ) * 2 ^ m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.Icc 1 m, 96 * (m : ℝ) * 2 ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi, him⟩ := Finset.mem_Icc.mp hi
        exact hthird m i hi him
      _ ≤ (96 * (m : ℝ)) * (2 * 2 ^ m) := width_sum_le m _ (by positivity)
      _ = _ := by ring
  have hsum : weighted M W (fun m i j l => (patternCount N m i j l : ℝ)) -
      weighted M W (patternTerm N) =
      ∑ m ∈ Finset.Icc 1 M, ∑ i ∈ Finset.Icc 1 m,
        ∑ j ∈ Finset.Icc 1 (min i (m - 1)), ∑ l ∈ Finset.Icc 1 j, delta m i j l := by
    simp only [weighted, ← Finset.sum_sub_distrib, ← mul_sub, delta]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 M, 192 * (M : ℝ) * 2 ^ m := by
      refine Finset.sum_le_sum fun m hm => (hsecond m).trans ?_
      gcongr
      exact_mod_cast (Finset.mem_Icc.mp hm).2
    _ ≤ (192 * (M : ℝ)) * (2 * 2 ^ M) := width_sum_le M _ (by positivity)
    _ = _ := by ring

/-- A positive binary square with a repeated block of exactly w bits. -/
def atWidth (w n : ℕ) : Prop :=
  0 < w ∧ ∃ x : ℤ, (2 : ℤ) ^ (w - 1) ≤ x ∧ x < 2 ^ w ∧
    (n : ℤ) = (2 ^ w + 1) * x

/-- Ordered representations with the specified block width at each position. -/
noncomputable def labelled (N : ℕ) (v : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin 4 => Finset.range (N + 1)).filter fun f =>
    (∀ k, atWidth (v k) (f k)) ∧ (∑ k, f k) = N

/-- Different assignments of the four widths, discarding duplicates when widths coincide. -/
noncomputable def placements (m i j l : ℕ) : Finset (Fin 4 → ℕ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).image fun (σ : Equiv.Perm (Fin 4)) =>
    ![l, j, i, m] ∘ σ

/-- The permutation list has at most twenty-four different width placements. -/
theorem placements_le (m i j l : ℕ) : (placements m i j l).card ≤ 24 := by
  calc
    (placements m i j l).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin 4))).card :=
      Finset.card_image_le
    _ = 24 := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide

/-- The range bound for a coordinate follows from the total of the natural summands. -/
private theorem mem_labelled {N : ℕ} {v f : Fin 4 → ℕ} :
    f ∈ labelled N v ↔ (∀ k, atWidth (v k) (f k)) ∧ (∑ k, f k) = N := by
  simp only [labelled, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨fun k => ?_, h⟩⟩
  have hk : f k ≤ ∑ a, f a := Finset.single_le_sum (fun a _ => Nat.zero_le (f a))
    (Finset.mem_univ k)
  omega

/-- At a positive binary width, half the upper bound is the lower bound. -/
private theorem half_width {w : ℕ} (hw : 1 ≤ w) (x : ℤ) :
    (2 : ℤ) ^ w ≤ 2 * x ↔ (2 : ℤ) ^ (w - 1) ≤ x := by
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hw, pow_succ']
  omega

/-- Convert a nonnegative weighted coefficient to the summand recorded in a labelled tuple. -/
private theorem cast_weight (w : ℕ) {x : ℤ} (hx : (2 : ℤ) ^ (w - 1) ≤ x) :
    (↑(((2 : ℤ) ^ w + 1) * x).toNat : ℤ) = (2 ^ w + 1) * x := by
  have hx' : 0 ≤ x := (show (0 : ℤ) ≤ (2 : ℤ) ^ (w - 1) by positivity).trans hx
  exact Int.toNat_of_nonneg (by positivity)

/-- Cardinality of the sorted-width placement by keeping the shortest coefficient first. -/
private theorem sorted_labelled_card (N m i j l : ℕ) (hl : 1 ≤ l) (hlj : l ≤ j)
    (hji : j ≤ i) (him : i ≤ m) : (labelled N ![l, j, i, m]).card = patternCount N m i j l := by
  classical
  have hj : 1 ≤ j := hl.trans hlj
  have hi : 1 ≤ i := hj.trans hji
  have hm : 1 ≤ m := hi.trans him
  let v : Fin 4 → ℕ := ![l, j, i, m]
  let fiber := fun w : ℤ => tripleSet (2 ^ m) (2 ^ i) (2 ^ j) (N - (2 ^ l + 1) * w)
  let params := (Finset.Ico ((2 : ℤ) ^ (l - 1)) (2 ^ l)).sigma fiber
  let coeff : (Σ _ : ℤ, ℤ × ℤ × ℤ) → Fin 4 → ℤ :=
    fun q => ![q.1, q.2.2.2, q.2.2.1, q.2.1]
  let encode := fun q k => (((2 : ℤ) ^ (v k) + 1) * coeff q k).toNat
  have hpos (k : Fin 4) : 0 < v k := by
    fin_cases k <;> simp [v] <;> omega
  have hpoint (q : Σ _ : ℤ, ℤ × ℤ × ℤ) : q ∈ params ↔
      (∀ k, (2 : ℤ) ^ (v k - 1) ≤ coeff q k ∧ coeff q k < 2 ^ (v k)) ∧
        (∑ k, ((2 : ℤ) ^ (v k) + 1) * coeff q k) = N := by
    rcases q with ⟨w, x, u, z⟩
    simp [params, Finset.mem_sigma, fiber, mem_tripleSet_iff, triple,
      Finset.mem_Ico, half_width hm, half_width hi, half_width hj, coeff, v,
      Fin.forall_fin_succ, Fin.sum_univ_four]
    omega
  have hcard : (labelled N v).card = params.card := by
    symm
    refine Finset.card_bij (fun q _ => encode q) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hb, ht⟩ := (hpoint q).mp hq
      refine mem_labelled.mpr ⟨fun k => ⟨hpos k, coeff q k, (hb k).1, (hb k).2,
        cast_weight _ (hb k).1⟩, ?_⟩
      have he : ((∑ k, encode q k : ℕ) : ℤ) = N := by
        rw [Nat.cast_sum, ← ht]
        exact Finset.sum_congr rfl fun k _ => cast_weight _ (hb k).1
      exact_mod_cast he
    · intro q hq r hr he
      have hq' := (hpoint q).mp hq
      have hr' := (hpoint r).mp hr
      have eq_coeff (k : Fin 4) : coeff q k = coeff r k := by
        have he' := congrArg (fun f : Fin 4 → ℕ => (f k : ℤ)) he
        change (encode q k : ℤ) = (encode r k : ℤ) at he'
        rw [show (encode q k : ℤ) = _ from cast_weight _ (hq'.1 k).1,
          show (encode r k : ℤ) = _ from cast_weight _ (hr'.1 k).1] at he'
        exact mul_left_cancel₀ (show (2 : ℤ) ^ (v k) + 1 ≠ 0 by positivity) he'
      rcases q with ⟨w, x, u, z⟩
      rcases r with ⟨w', x', u', z'⟩
      obtain rfl : w = w' := eq_coeff 0
      obtain rfl : x = x' := eq_coeff 3
      obtain rfl : u = u' := eq_coeff 2
      obtain rfl : z = z' := eq_coeff 1
      rfl
    · intro f hf
      obtain ⟨hwidth, hsum⟩ := mem_labelled.mp hf
      choose g hlo hhi he using fun k => (hwidth k).2
      let q : Σ _ : ℤ, ℤ × ℤ × ℤ := ⟨g 0, g 3, g 2, g 1⟩
      have hcoeff : coeff q = g := by funext k; fin_cases k <;> rfl
      refine ⟨q, (hpoint q).mpr ?_, ?_⟩
      · rw [hcoeff]
        refine ⟨fun k => ⟨hlo k, hhi k⟩, ?_⟩
        simp_rw [← he, ← Nat.cast_sum, hsum]
      · funext k
        change (((2 : ℤ) ^ (v k) + 1) * coeff q k).toNat = f k
        rw [hcoeff, ← he, Int.toNat_natCast]
  exact hcard.trans (Finset.card_sigma _ _)

/-- Relabelling the coordinates preserves the count even when some widths coincide. -/
theorem labelled_card (N m i j l : ℕ) (hl : 1 ≤ l) (hlj : l ≤ j)
    (hji : j ≤ i) (him : i ≤ m) (v : Fin 4 → ℕ) (hv : v ∈ placements m i j l) :
    (labelled N v).card = patternCount N m i j l := by
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hv
  rw [← sorted_labelled_card N m i j l hl hlj hji him]
  symm
  let e := Equiv.piCongrLeft' (fun _ : Fin 4 => ℕ) σ.symm
  refine Finset.card_equiv e fun f => ?_
  change f ∈ labelled N ![l, j, i, m] ↔ f ∘ σ ∈ labelled N (![l, j, i, m] ∘ σ)
  simp only [mem_labelled, Function.comp_apply]
  rw [show (∑ k, f (σ k)) = ∑ k, f k from Equiv.sum_comp σ f]
  exact and_congr (σ.surjective.forall (p := fun k => atWidth (![l, j, i, m] k) (f k)))
    Iff.rfl

/-!
## Applying the width estimate to the ordered representation count

Every placement of a sorted width pattern has the same count. Summing over placements
therefore supplies the weights for the finite error estimate.
-/

/-- The ordered count over positive widths with at most two blocks of largest width. -/
noncomputable def orderedByWidths (N M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ i ∈ Finset.Icc 1 m,
    ∑ j ∈ Finset.Icc 1 (min i (m - 1)), ∑ l ∈ Finset.Icc 1 j,
      ∑ v ∈ placements m i j l, ((labelled N v).card : ℝ)

/-- The corresponding weighted line estimate through largest width `M`. -/
noncomputable def estimateThrough (N M : ℕ) : ℝ :=
  weighted M (fun m i j l => (placements m i j l).card) (patternTerm N)

/-- The ordered count and its line estimate differ by at most `384 * M * 2 ^ M`. -/
theorem ordered_error (N M : ℕ) :
    |orderedByWidths N M - estimateThrough N M| ≤ 384 * (M : ℝ) * 2 ^ M := by
  let W (m i j l : ℕ) := (placements m i j l).card
  have hcount : orderedByWidths N M =
      weighted M W (fun m i j l => (patternCount N m i j l : ℝ)) := by
    unfold orderedByWidths weighted
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun i hi => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hl, hlj⟩ := Finset.mem_Icc.mp hl
    have hji := (Finset.mem_Icc.mp hj).2.trans (min_le_left _ _)
    have him := (Finset.mem_Icc.mp hi).2
    calc
      _ = ∑ _ ∈ placements m i j l, (patternCount N m i j l : ℝ) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        exact_mod_cast labelled_card N m i j l hl hlj hji him v hv
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, W]
  rw [hcount]
  exact weighted_error N M W placements_le

end BinarySquares.Line

namespace BinarySquares

/-- Mixed ordered tuples with no zero coordinate. -/
noncomputable def positiveOrdered (N : ℕ) : Finset (Fin 4 → ℕ) := by
  classical
  exact (mixedOrdered N).filter fun f => ∀ i, 0 < f i

/-- A sorted tuple that contains zero or has a repeated entry. -/
noncomputable def badSet (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := by
  classical
  exact (mixedSet N).filter fun v =>
    v.1 = 0 ∨ v.1 = v.2.1 ∨ v.2.1 = v.2.2.1 ∨ v.2.2.1 = v.2.2.2

end BinarySquares

/-!
The nested width sum is the cardinality of a finite set whose elements record
a sorted pattern, a placement, and a represented tuple. Forgetting both
width records gives a bijection because the tuple determines its widths
coordinate by coordinate and sorting determines their unique monotone order.
-/

namespace BinarySquares

/-- The canonical width of a positive binary square is positive. -/
private theorem width_pos {n : ℕ} (hn : Positive n) : 0 < blockWidth n := by
  have h : 0 < (Nat.digits 2 n).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn.1.ne')
  rw [digits_length_eq (Or.inr hn)] at h
  omega

/-- A width label is equivalent to positivity and equality with the canonical width. -/
private theorem width_atWidth {w n : ℕ} :
    Line.atWidth w n ↔ Positive n ∧ blockWidth n = w := by
  have hb : 1 < (2 : ℕ) := by decide
  constructor
  · rintro ⟨hw, x, hlo, hhi, he⟩
    have hx : 0 ≤ x := (show (0 : ℤ) ≤ 2 ^ (w - 1) by positivity).trans hlo
    lift x to ℕ using hx
    have hlo' : (2 : ℕ) ^ (w - 1) ≤ x := by exact_mod_cast hlo
    have hhi' : x < (2 : ℕ) ^ w := by exact_mod_cast hhi
    have he' : n = x * (2 ^ w + 1) := by exact_mod_cast (he.trans (mul_comm _ _))
    have hx' : 0 < x := (by positivity : 0 < (2 : ℕ) ^ (w - 1)).trans_le hlo'
    have hn : 0 < n := he' ▸ Nat.mul_pos hx' (by positivity)
    have hd : (Nat.digits 2 x).length = w := by
      have h₁ := (Nat.lt_digits_length_iff hb x).2 hlo'
      have h₂ := (Nat.digits_length_le_iff hb x).2 hhi'
      omega
    have hdup : Nat.digits 2 n = Nat.digits 2 x ++ Nat.digits 2 x := by
      rw [Nat.digits_append_digits (by decide), hd, he', Nat.mul_add, Nat.mul_one,
        Nat.mul_comm x (2 ^ w), Nat.add_comm]
    refine ⟨⟨hn, w, x, hw, hlo', hhi', he'⟩, ?_⟩
    rw [blockWidth, hdup, List.length_append, hd]
    omega
  · rintro ⟨hn, rfl⟩
    obtain ⟨hl, he⟩ := coeff_spec (Or.inr hn)
    have hw := width_pos hn
    refine ⟨hw, (blockCoeff n : ℤ), ?_, ?_, ?_⟩
    · exact_mod_cast (Nat.lt_digits_length_iff hb (blockCoeff n)).1
        (show blockWidth n - 1 < (Nat.digits 2 (blockCoeff n)).length by omega)
    · exact_mod_cast coeff_lt (Or.inr hn)
    · exact_mod_cast (he.trans (mul_comm _ _))

/-- A summand bounded by the total cannot have width greater than the cutoff. -/
private theorem width_le_cutoff {n N M : ℕ} (hM : 2 * N < 4 ^ (M + 1))
    (hn : n = 0 ∨ Positive n) (hle : n ≤ N) : blockWidth n ≤ M := by
  by_contra! hm
  have hlo := smaller_scale_bound hn hm
  rw [pow_succ', show (4 : ℕ) = 2 ^ 2 by decide, pow_right_comm 2 2 M] at hM
  omega

/-- The labelled fibre fixes each canonical width and the total. -/
private theorem width_labelled {N : ℕ} {v f : Fin 4 → ℕ} :
    f ∈ Line.labelled N v ↔
      (∀ k, Positive (f k)) ∧ blockWidth ∘ f = v ∧ (∑ k, f k) = N := by
  simp only [Line.mem_labelled, width_atWidth, funext_iff, Function.comp_apply,
    forall_and, and_assoc]

/-- All placements of one monotone pattern give the same sorted vector of widths. -/
private theorem width_sorted {m i j l : ℕ} {v f : Fin 4 → ℕ}
    (hlj : l ≤ j) (hji : j ≤ i) (him : i ≤ m) (hv : v ∈ Line.placements m i j l)
    (hw : blockWidth ∘ f = v) : blockWidth ∘ (f ∘ Tuple.sort f) = ![l, j, i, m] := by
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hv
  have hperm : (blockWidth ∘ f) ∘ σ.symm = ![l, j, i, m] := by
    rw [hw, ← hσ]
    funext k
    simp
  have hmono : Monotone (![l, j, i, m] : Fin 4 → ℕ) := by
    apply Fin.monotone_iff_le_succ.mpr
    exact Fin.forall_fin_succ.mpr ⟨hlj, Fin.forall_fin_two.mpr ⟨hji, him⟩⟩
  exact (Tuple.unique_monotone (width_mono.comp (Tuple.monotone_sort f))
    (hperm.symm ▸ hmono)).trans hperm

/-- A largest-to-smallest width pattern, a placement, and a represented tuple. -/
private abbrev WidthCell :=
  Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : (Fin 4 → ℕ), Fin 4 → ℕ

/-- Expand the nested sum as a single finite set of labelled representations. -/
private noncomputable def widthCells (N M : ℕ) : Finset WidthCell :=
  (Finset.Icc 1 M).sigma fun m => (Finset.Icc 1 m).sigma fun i =>
    (Finset.Icc 1 (min i (m - 1))).sigma fun j => (Finset.Icc 1 j).sigma fun l =>
      (Line.placements m i j l).sigma fun v => Line.labelled N v

/-- Membership imposes the sorted width bounds, a placement, and its fibre. -/
private theorem width_cell_iff {N M m i j l : ℕ} {v f : Fin 4 → ℕ} :
    (⟨m, i, j, l, v, f⟩ : WidthCell) ∈ widthCells N M ↔
      (1 ≤ l ∧ l ≤ j ∧ j ≤ i ∧ i ≤ m ∧ j < m ∧ m ≤ M) ∧
      v ∈ Line.placements m i j l ∧ f ∈ Line.labelled N v := by
  simp only [widthCells, Finset.mem_sigma, Finset.mem_Icc, le_min_iff]
  constructor
  · rintro ⟨⟨hm, hM⟩, ⟨hi, him⟩, ⟨hj, hji, hjm⟩, ⟨hl, hlj⟩, hv, hf⟩
    exact ⟨⟨hl, hlj, hji, him, by omega, hM⟩, hv, hf⟩
  · rintro ⟨⟨hl, hlj, hji, him, hjm, hM⟩, hv, hf⟩
    exact ⟨⟨by omega, hM⟩, ⟨by omega, him⟩, ⟨by omega, hji, by omega⟩, ⟨hl, hlj⟩, hv, hf⟩

/-- Each positive ordered mixed representation occurs in exactly one width fibre. -/
theorem width_count (N M : ℕ) (hM : 2 * N < 4 ^ (M + 1)) :
    Line.orderedByWidths N M = ((positiveOrdered N).card : ℝ) := by
  classical
  have hcard : (widthCells N M).card = (positiveOrdered N).card := by
    refine Finset.card_bij (fun x _ => x.2.2.2.2.2) ?_ ?_ ?_
    · rintro ⟨m, i, j, l, v, f⟩ hf
      obtain ⟨⟨_, hlj, hji, him, hjm, _⟩, hv, hlabel⟩ := width_cell_iff.mp hf
      obtain ⟨hp, hw, hs⟩ := width_labelled.mp hlabel
      let σ := Tuple.sort f
      let g := f ∘ σ
      have hsorted := width_sorted hlj hji him hv hw
      have hgap : blockWidth (g 1) < blockWidth (g 3) := by
        rw [show blockWidth (g 1) = j from congrFun hsorted 1,
          show blockWidth (g 3) = m from congrFun hsorted 3]
        exact hjm
      have hlong := (review_longest (Tuple.monotone_sort f)).2 hgap
      have hmixed : LiteralMixed N f :=
        (review_perm N f σ).mp
          ⟨fun k => Or.inr ((review_word (g k)).mp (hp (σ k))),
            (Equiv.sum_comp σ f).trans hs, hlong⟩
      exact Finset.mem_filter.mpr ⟨(review_ordered_iff N f).mpr hmixed, fun k => (hp k).1⟩
    · rintro ⟨m, i, j, l, v, f⟩ ha ⟨m', i', j', l', v', f'⟩ hb hf
      change f = f' at hf
      subst f'
      obtain ⟨⟨_, hlj, hji, him, _, _⟩, hv, hlabel⟩ := width_cell_iff.mp ha
      obtain ⟨⟨_, hlj', hji', him', _, _⟩, hv', hlabel'⟩ := width_cell_iff.mp hb
      have hw := (width_labelled.mp hlabel).2.1
      have hw' := (width_labelled.mp hlabel').2.1
      have he := (width_sorted hlj hji him hv hw).symm.trans
        (width_sorted hlj' hji' him' hv' hw')
      obtain rfl : l = l' := congrFun he 0
      obtain rfl : j = j' := congrFun he 1
      obtain rfl : i = i' := congrFun he 2
      obtain rfl : m = m' := congrFun he 3
      obtain rfl : v = v' := hw.symm.trans hw'
      rfl
    · intro f hf
      obtain ⟨hf, hpos⟩ := Finset.mem_filter.mp hf
      have hlit := (review_ordered_iff N f).mp hf
      have hp (k : Fin 4) : Positive (f k) := by
        rcases hlit.1 k with hz | hword
        · exact ((hpos k).ne' hz).elim
        · exact (review_word (f k)).mpr hword
      let σ := Tuple.sort f
      let g := f ∘ σ
      let w := blockWidth ∘ g
      let v := blockWidth ∘ f
      have hg := Tuple.monotone_sort f
      have hmono : Monotone w := width_mono.comp hg
      have hgap : w 1 < w 3 :=
        (review_longest hg).mp ((review_perm N f σ).mpr hlit).2.2
      have hbound (k : Fin 4) : f k ≤ N := by
        rw [← hlit.2.1]
        exact Finset.single_le_sum (fun a _ => Nat.zero_le (f a)) (Finset.mem_univ k)
      have hlo : 1 ≤ w 0 := width_pos (hp (σ 0))
      have hhi : w 3 ≤ M := width_le_cutoff hM (Or.inr (hp (σ 3))) (hbound (σ 3))
      have hw : w = ![w 0, w 1, w 2, w 3] := (review_unpack w).symm
      have hv : v ∈ Line.placements (w 3) (w 2) (w 1) (w 0) := by
        refine Finset.mem_image.mpr ⟨σ.symm, Finset.mem_univ _, ?_⟩
        change ![w 0, w 1, w 2, w 3] ∘ σ.symm = v
        rw [← hw]
        funext k
        simp [w, g, v]
      refine ⟨⟨w 3, w 2, w 1, w 0, v, f⟩, width_cell_iff.mpr ?_, rfl⟩
      exact ⟨⟨hlo, hmono (by decide), hmono (by decide), hmono (by decide), hgap, hhi⟩,
        hv, width_labelled.mpr ⟨hp, rfl, hlit.2.1⟩⟩
  rw [← hcard]
  simp only [widthCells, Finset.card_sigma, Nat.cast_sum, Line.orderedByWidths]

/-!
In each of the four cases, record the width of the second summand and the
coefficient of one known summand. The weighted residual determines the
longest width. Subtracting the common lower endpoint of the shorter
coefficient band then lets the two-coordinate uniqueness lemma recover
the remaining summands.
-/

/-- The value at a given width is below the square of its scale. -/
private theorem tie_scale_upper {n : ℕ} (hn : n = 0 ∨ Positive n) :
    n < (2 ^ blockWidth n) ^ 2 := by
  rw [← pow_mul, ← Nat.digits_length_le_iff (by decide), digits_length_eq hn]
  omega

/-- A width gap bounds the shorter value by half the longer scale squared. -/
private theorem tie_short_upper {b d : ℕ} (hb : b = 0 ∨ Positive b)
    (hbd : blockWidth b < blockWidth d) : 2 * b < (2 ^ blockWidth d) ^ 2 := by
  calc
    2 * b < 2 * (2 ^ blockWidth b) ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (tie_scale_upper hb) (by decide)
    _ ≤ (2 ^ blockWidth d) ^ 2 := by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The residual sum separates shorter and longer scales even with multiplicities. -/
private theorem tie_width_le {b d b' d' p q : ℕ} (hb : b = 0 ∨ Positive b)
    (hd : d = 0 ∨ Positive d) (hd' : d' = 0 ∨ Positive d')
    (hbd : blockWidth b < blockWidth d) (hp : p ≤ 2) (hq : 0 < q)
    (hs : p * b + q * d = p * b' + q * d') : blockWidth d' ≤ blockWidth d := by
  by_contra! hlong
  let D := (2 : ℕ) ^ blockWidth d
  have hshort : p * b < q * D ^ 2 := calc
    _ ≤ 2 * b := Nat.mul_le_mul_right b hp
    _ < D ^ 2 := tie_short_upper hb hbd
    _ ≤ _ := Nat.le_mul_of_pos_left _ hq
  have htop : q * d < q * D ^ 2 := Nat.mul_lt_mul_of_pos_left (tie_scale_upper hd) hq
  have hlong' : q * (2 * D ^ 2) ≤ q * d' :=
    Nat.mul_le_mul_left q (smaller_scale_bound hd' hlong)
  rw [Nat.mul_left_comm] at hlong'
  omega

/-- Subtract the common lower endpoint of the multiplied coefficient band. -/
private theorem tie_coeff_band {b p : ℕ} (hb : b = 0 ∨ Positive b) (hp : p ≤ 2) :
    ∃ x < 2 ^ blockWidth b,
      p * blockCoeff b = p * (2 ^ blockWidth b / 2) + x := by
  let J := (2 : ℕ) ^ blockWidth b
  have hlo : J / 2 ≤ blockCoeff b := by
    by_cases hz : blockWidth b = 0
    · simp [J, hz]
    have hpow : J = 2 ^ (blockWidth b - 1) * 2 := by
      dsimp [J]
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ blockWidth b)]
    have hbase : 2 ^ (blockWidth b - 1) ≤ blockCoeff b :=
      (Nat.lt_digits_length_iff (by decide) _).1 (by rw [(coeff_spec hb).1]; omega)
    omega
  have hup : blockCoeff b < J := coeff_lt hb
  have hmul := Nat.mul_le_mul_right (blockCoeff b - J / 2) hp
  refine ⟨p * (blockCoeff b - J / 2), by omega, ?_⟩
  rw [← Nat.mul_add, Nat.add_sub_of_le hlo]

/-- Recover the two summands from the shorter width and their weighted residual. -/
private theorem tie_pair {b d b' d' p q : ℕ} (hb : b = 0 ∨ Positive b)
    (hd : d = 0 ∨ Positive d) (hb' : b' = 0 ∨ Positive b')
    (hd' : d' = 0 ∨ Positive d') (hbd : blockWidth b < blockWidth d)
    (hbd' : blockWidth b' < blockWidth d') (hp : 0 < p) (hp2 : p ≤ 2) (hq : 0 < q)
    (hj : blockWidth b = blockWidth b') (hs : p * b + q * d = p * b' + q * d') :
    b = b' ∧ d = d' := by
  have hm := le_antisymm (tie_width_le hb' hd' hd hbd' hp2 hq hs.symm)
    (tie_width_le hb hd hd' hbd hp2 hq hs)
  obtain ⟨x, hx, hcoef⟩ := tie_coeff_band hb hp2
  obtain ⟨x', hx', hcoef'⟩ := tie_coeff_band hb' hp2
  rw [← hj] at hx' hcoef'
  rw [(coeff_spec hb).2, (coeff_spec hd).2, (coeff_spec hb').2, (coeff_spec hd').2,
    ← hj, ← hm] at hs
  simp only [← Nat.mul_assoc, hcoef, hcoef', Nat.add_mul] at hs
  have he :
      x * (2 ^ blockWidth b + 1) + (q * blockCoeff d) * (2 ^ blockWidth d + 1) =
      x' * (2 ^ blockWidth b + 1) + (q * blockCoeff d') * (2 ^ blockWidth d + 1) := by
    omega
  obtain ⟨hex, hey⟩ := pair_coeffs hbd hx hx' he
  exact ⟨blockCoeff_inj hb hb' (Nat.eq_of_mul_eq_mul_left hp (by omega)),
    blockCoeff_inj hd hd' (Nat.eq_of_mul_eq_mul_left hq hey)⟩

/-- A zero or tie case injects into the shorter width and one known coefficient. -/
private theorem tie_case_card {N M : ℕ} (hM : 2 * N < 4 ^ (M + 1))
    (P : (ℕ × ℕ × ℕ × ℕ) → Prop) [DecidablePred P]
    (pick : (ℕ × ℕ × ℕ × ℕ) → ℕ) {p q : ℕ} (hp : 0 < p) (hp2 : p ≤ 2) (hq : 0 < q)
    (hpick : pick = (fun v => v.1) ∨ pick = (fun v => v.2.2.1))
    (hsum : ∀ v, Mixed N v → P v → pick v + p * v.2.1 + q * v.2.2.2 = N) :
    ((mixedSet N).filter P).card ≤ M * 2 ^ M := by
  let code (v : ℕ × ℕ × ℕ × ℕ) := (blockWidth v.2.1, blockCoeff (pick v))
  let box := Finset.range M ×ˢ Finset.range (2 ^ M)
  have hpick_square {v} (hv : Mixed N v) : pick v = 0 ∨ Positive (pick v) := by
    rcases v with ⟨a, b, c, d⟩
    rcases hpick with he | he <;> rw [he]
    · exact hv.1
    · exact hv.2.2.1
  have hcard : ((mixedSet N).filter P).card ≤ box.card := by
    apply Finset.card_le_card_of_injOn code
    · rintro ⟨a, b, c, d⟩ hv
      have hmixed := mixed_of_mem (Finset.mem_filter.mp hv).1
      have hcoeff := coeff_lt (hpick_square hmixed)
      obtain ⟨_, hb, _, hd, hab, hbc, hcd, htotal, hlen⟩ := hmixed
      have hwidth := width_le_cutoff hM hd (by omega)
      have hpick_le : pick (a, b, c, d) ≤ d := by
        rcases hpick with he | he <;> rw [he] <;> dsimp <;> omega
      change code (a, b, c, d) ∈ box
      simp only [code, box, Finset.mem_product, Finset.mem_range]
      exact ⟨(width_lt_of_length_lt hb hd hlen).trans_le hwidth,
        hcoeff.trans_le
          (Nat.pow_le_pow_right (by decide) ((width_mono hpick_le).trans hwidth))⟩
    · rintro ⟨a, b, c, d⟩ hv ⟨a', b', c', d'⟩ hw he
      obtain ⟨hv, hPv⟩ := Finset.mem_filter.mp hv
      obtain ⟨hw, hPw⟩ := Finset.mem_filter.mp hw
      have hmixed := mixed_of_mem hv
      have hmixed' := mixed_of_mem hw
      have hknown := blockCoeff_inj (hpick_square hmixed) (hpick_square hmixed')
        (congrArg Prod.snd he)
      have hs := hsum _ hmixed hPv
      have hs' := hsum _ hmixed' hPw
      obtain ⟨_, hb, _, hd, _, _, _, htotal, hlen⟩ := hmixed
      obtain ⟨_, hb', _, hd', _, _, _, htotal', hlen'⟩ := hmixed'
      dsimp only at hs hs'
      rw [hknown] at hs
      obtain ⟨hb_eq, hd_eq⟩ :=
        tie_pair hb hd hb' hd' (width_lt_of_length_lt hb hd hlen)
          (width_lt_of_length_lt hb' hd' hlen') hp hp2 hq (congrArg Prod.fst he) (by omega)
      -- The fixed coordinate, b, d and the total now determine the fourth entry.
      rcases hpick with h | h <;> rw [h] at hknown <;> dsimp only at hknown <;>
        simp only [Prod.mk.injEq] <;> omega
  simpa [box] using hcard

/-- Cover mixed tuples containing zeros or ties by four width and coefficient boxes. -/
theorem bad_bound (N M : ℕ) (hM : 2 * N < 4 ^ (M + 1)) :
    (badSet N).card ≤ 4 * M * 2 ^ M := by
  classical
  let zero := (mixedSet N).filter fun v => v.1 = 0
  let bottom := (mixedSet N).filter fun v => v.1 = v.2.1
  let middle := (mixedSet N).filter fun v => v.2.1 = v.2.2.1
  let top := (mixedSet N).filter fun v => v.2.2.1 = v.2.2.2
  have hzero : zero.card ≤ M * 2 ^ M := by
    refine tie_case_card hM _ (fun v => v.2.2.1) (p := 1) (q := 1)
      (by decide) (by decide) (by decide) (Or.inr rfl) ?_
    rintro ⟨a, b, c, d⟩ ⟨_, _, _, _, _, _, _, hs, _⟩ ha
    dsimp at ha ⊢
    omega
  have hbottom : bottom.card ≤ M * 2 ^ M := by
    refine tie_case_card hM _ (fun v => v.2.2.1) (p := 2) (q := 1)
      (by decide) (by decide) (by decide) (Or.inr rfl) ?_
    rintro ⟨a, b, c, d⟩ ⟨_, _, _, _, _, _, _, hs, _⟩ hab
    dsimp at hab ⊢
    omega
  have hmiddle : middle.card ≤ M * 2 ^ M := by
    refine tie_case_card hM _ (fun v => v.1) (p := 2) (q := 1)
      (by decide) (by decide) (by decide) (Or.inl rfl) ?_
    rintro ⟨a, b, c, d⟩ ⟨_, _, _, _, _, _, _, hs, _⟩ hbc
    dsimp at hbc ⊢
    omega
  have htop : top.card ≤ M * 2 ^ M := by
    refine tie_case_card hM _ (fun v => v.1) (p := 1) (q := 2)
      (by decide) (by decide) (by decide) (Or.inl rfl) ?_
    rintro ⟨a, b, c, d⟩ ⟨_, _, _, _, _, _, _, hs, _⟩ hcd
    dsimp at hcd ⊢
    omega
  have hcases : badSet N = zero ∪ bottom ∪ middle ∪ top := by
    ext v
    simp only [badSet, zero, bottom, middle, top, Finset.mem_filter, Finset.mem_union]
    tauto
  have hzb := Finset.card_union_le zero bottom
  have hzbm := Finset.card_union_le (zero ∪ bottom) middle
  have hzbmt := Finset.card_union_le (zero ∪ bottom ∪ middle) top
  rw [hcases, Nat.mul_assoc]
  omega

/-- Outside the zero and tie cases a mixed tuple has positive, strictly increasing entries. -/
private theorem perm_good {N : ℕ} {v : ℕ × ℕ × ℕ × ℕ}
    (hv : v ∈ mixedSet N) (hgood : v ∉ badSet N) :
    0 < mixedCoordinates v 0 ∧ StrictMono (mixedCoordinates v) := by
  classical
  rcases v with ⟨a, b, c, d⟩
  obtain ⟨_, _, _, _, hab, hbc, hcd, _, _⟩ := mixed_of_mem hv
  have hn : ¬ (a = 0 ∨ a = b ∨ b = c ∨ c = d) :=
    fun h => hgood (Finset.mem_filter.mpr ⟨hv, h⟩)
  simp only [not_or] at hn
  refine ⟨Nat.pos_of_ne_zero hn.1, Fin.strictMono_iff_lt_succ.mpr ?_⟩
  exact Fin.forall_fin_succ.mpr ⟨lt_of_le_of_ne hab hn.2.1, Fin.forall_fin_two.mpr
    ⟨lt_of_le_of_ne hbc hn.2.2.1, lt_of_le_of_ne hcd hn.2.2.2⟩⟩

/-- Sorting a permutation of a monotone tuple recovers that tuple. -/
private theorem perm_sort {f : Fin 4 → ℕ} (hf : Monotone f) (σ : Equiv.Perm (Fin 4)) :
    (f ∘ σ) ∘ Tuple.sort (f ∘ σ) = f := by
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort, Tuple.sort_eq_refl_iff_monotone.mpr hf]
  rfl

/-- Each positive tuple with distinct entries contributes all twenty-four orders. -/
theorem order_transfer (N : ℕ) :
    24 * (mixedSet N).card ≤ (positiveOrdered N).card + 24 * (badSet N).card := by
  classical
  let good := mixedSet N \ badSet N
  let assignments := good ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4)))
  let encode (p : (ℕ × ℕ × ℕ × ℕ) × Equiv.Perm (Fin 4)) : Fin 4 → ℕ :=
    mixedCoordinates p.1 ∘ p.2
  have hpart : good.card + (badSet N).card = (mixedSet N).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hcard : assignments.card ≤ (positiveOrdered N).card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro p hp
      have ⟨hv, hb⟩ := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1
      obtain ⟨hpos, hmono⟩ := perm_good hv hb
      refine Finset.mem_filter.mpr ⟨?_, fun i => hpos.trans_le (hmono.monotone (Fin.zero_le _))⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩
    · rintro ⟨v, σ⟩ hp ⟨w, τ⟩ hq he
      obtain ⟨hv, hvbad⟩ := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1
      obtain ⟨hw, hwbad⟩ := Finset.mem_sdiff.mp (Finset.mem_product.mp hq).1
      have hvm := (perm_good hv hvbad).2
      have hwm := (perm_good hw hwbad).2
      change mixedCoordinates v ∘ σ = mixedCoordinates w ∘ τ at he
      have hs := congrArg (fun f : Fin 4 → ℕ => f ∘ Tuple.sort f) he
      rw [perm_sort hvm.monotone, perm_sort hwm.monotone] at hs
      have hvw : v = w := Prod.ext (congrFun hs 0)
        (Prod.ext (congrFun hs 1) (Prod.ext (congrFun hs 2) (congrFun hs 3)))
      subst w
      exact Prod.ext rfl (Equiv.ext fun i => hvm.injective (congrFun he i))
  have h24 : assignments.card = good.card * 24 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  omega

/-- The line sum approximates both literal mixed counts with explicit finite errors. -/
theorem count_error (N M : ℕ) (hM : 2 * N < 4 ^ (M + 1)) :
    |((mixedOrdered N).card : ℝ) - Line.estimateThrough N M| ≤ 480 * (M : ℝ) * 2 ^ M ∧
    |((mixedSet N).card : ℝ) - Line.estimateThrough N M / 24| ≤ 20 * (M : ℝ) * 2 ^ M := by
  classical
  have hpositive : (positiveOrdered N).card ≤ (mixedOrdered N).card :=
    Finset.card_filter_le _ _
  have h₁ : ((positiveOrdered N).card : ℝ) ≤ (mixedOrdered N).card := by
    exact_mod_cast hpositive
  have h₂ : ((mixedOrdered N).card : ℝ) ≤ 24 * (mixedSet N).card := by
    exact_mod_cast (mixed_order N).2
  have h₃ : 24 * ((mixedSet N).card : ℝ) ≤ (positiveOrdered N).card + 24 * (badSet N).card := by
    exact_mod_cast order_transfer N
  have hbad : ((badSet N).card : ℝ) ≤ 4 * (M : ℝ) * 2 ^ M := by
    exact_mod_cast bad_bound N M hM
  have herror := Line.ordered_error N M
  rw [width_count N M hM, abs_le] at herror
  have hnonneg : (0 : ℝ) ≤ (M : ℝ) * 2 ^ M := by positivity
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [h₁, h₂, h₃, hbad, herror.1, herror.2, hnonneg]

end BinarySquares

namespace BinarySquares

open scoped Classical

/-- All ordered representations, permitting zero and repeated binary squares. -/
noncomputable def allFour (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.range (N + 1)).filter fun f =>
    (∀ i, LiteralSquare (f i)) ∧ (∑ i, f i) = N

/-- One representative of each unordered representation. -/
noncomputable def sortedFour (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (allFour N).filter Monotone

/-- The exact contribution with three or four longest blocks. -/
noncomputable def exceptional (s : Finset (Fin 4 → ℕ)) : ℕ :=
  (s.filter fun f => 3 ≤ longestCount f).card

/-- Ordered approximation, adding back the exceptional count. -/
noncomputable def orderedEstimate (N : ℕ) : ℝ :=
  exceptional (allFour N) + Line.estimateThrough N (cutoff N)

/-- Unordered approximation with its own exceptional count. -/
noncomputable def sortedEstimate (N : ℕ) : ℝ :=
  exceptional (sortedFour N) + Line.estimateThrough N (cutoff N) / 24

open Filter Topology

/-- The mixed and exceptional ordered counts sum to the full ordered count. -/
private theorem perm_ordered_card (N : ℕ) :
    (mixedOrdered N).card + exceptional (allFour N) = (allFour N).card := by
  have h : (mixedOrdered N).card = (allFour N).card - exceptional (allFour N) :=
    (review_counts N).1
  rw [h]
  exact Nat.sub_add_cancel (Finset.card_filter_le _ _)

/-- The mixed and exceptional sorted counts sum to the full sorted count. -/
private theorem perm_sorted_card (N : ℕ) :
    (mixedSet N).card + exceptional (sortedFour N) = (sortedFour N).card := by
  have h : (mixedSet N).card = (sortedFour N).card - exceptional (sortedFour N) :=
    (review_counts N).2
  rw [h]
  exact Nat.sub_add_cancel (Finset.card_filter_le _ _)

/-- Increasing targets eventually place the cutoff above any fixed width. -/
private theorem perm_cutoff_tendsto : Tendsto cutoff atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (4 ^ k : ℕ)] with N hN
  have hpos : 0 < (4 : ℕ) ^ k := by positivity
  exact (Nat.le_log_iff_pow_le (by decide) (show 2 * N ≠ 0 by omega)).mpr (by omega)

/-- A linear lower bound for a count makes the width error small relative to it. -/
private theorem perm_relative_limit (C : ℕ → ℕ) (E : ℕ → ℝ)
    (hcount : ∀ᶠ N in atTop, N ≤ 2 ^ 31 * C N)
    (herr : ∀ N, |(C N : ℝ) - E N| ≤ 480 * (cutoff N : ℝ) * 2 ^ cutoff N) :
    Tendsto (fun N => E N / C N) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hdecay : Tendsto (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [pow_one] using
      tendsto_pow_const_div_const_pow_of_one_lt 1 (show 1 < (2 : ℝ) by norm_num)
  have hmajor : Tendsto (fun N => (480 * 2 ^ 32 : ℝ) *
      ((cutoff N : ℝ) / 2 ^ cutoff N)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (hdecay.comp perm_cutoff_tendsto).const_mul (480 * 2 ^ 32 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hcount] with N hN hC
  have hC' : (N : ℝ) ≤ 2 ^ 31 * (C N : ℝ) := by exact_mod_cast hC
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : 0 < (C N : ℝ) := by linarith only [hN', hC']
  let q : ℝ := 2 ^ cutoff N
  have hq : 0 < q := by dsimp [q]; positivity
  have hpow : (4 : ℝ) ^ cutoff N ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show (4 : ℕ) ^ cutoff N ≤ 2 * N from
      Nat.pow_log_le_self 4 (by omega))
  have hscale : q * q ≤ 2 ^ 32 * (C N : ℝ) := by
    calc
      q * q = (4 : ℝ) ^ cutoff N := by dsimp [q]; rw [← mul_pow]; norm_num
      _ ≤ 2 * (N : ℝ) := hpow
      _ ≤ 2 ^ 32 * (C N : ℝ) := by linarith only [hC']
  change dist (E N / C N) 1 ≤ (480 * 2 ^ 32) * ((cutoff N : ℝ) / q)
  rw [Real.dist_eq, div_sub_one hc.ne', abs_div, abs_of_pos hc, abs_sub_comm]
  calc
    _ ≤ (480 * (cutoff N : ℝ) * q) / C N :=
      div_le_div_of_nonneg_right (herr N) hc.le
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hc hq]
      linear_combination (480 * (cutoff N : ℝ)) * hscale

/-- The full literal counts have the same finite errors after restoring the exceptions. -/
theorem literal_error (N : ℕ) :
    |((allFour N).card : ℝ) - orderedEstimate N| ≤ 480 * (cutoff N : ℝ) * 2 ^ cutoff N ∧
    |((sortedFour N).card : ℝ) - sortedEstimate N| ≤ 20 * (cutoff N : ℝ) * 2 ^ cutoff N := by
  have cancel (a b c : ℝ) : a + b - (b + c) = a - c := by ring
  rw [← perm_ordered_card, ← perm_sorted_card, Nat.cast_add, Nat.cast_add,
    orderedEstimate, sortedEstimate, cancel, cancel]
  exact count_error N (cutoff N) (Nat.lt_pow_succ_log_self (by decide) _)

/-- Each estimate divided by the corresponding full count tends to one. -/
theorem literal_limit :
    Tendsto (fun N => orderedEstimate N / (allFour N).card) atTop (𝓝 1) ∧
    Tendsto (fun N => sortedEstimate N / (sortedFour N).card) atTop (𝓝 1) := by
  constructor
  · refine perm_relative_limit _ _ ?_ fun N => (literal_error N).1
    filter_upwards [eventually_ge_atTop (2 ^ 36 : ℕ)] with N hN
    have h := ((mixed_bounds N hN).1).1
    rw [← perm_ordered_card]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · refine perm_relative_limit _ _ ?_ fun N => ?_
    · filter_upwards [eventually_ge_atTop (2 ^ 36 : ℕ)] with N hN
      have h := ((mixed_bounds N hN).2).1
      rw [← perm_sorted_card]
      exact h.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    · refine (literal_error N).2.trans ?_
      have h : (0 : ℝ) ≤ (cutoff N : ℝ) * 2 ^ cutoff N := by positivity
      linarith only [h]

end BinarySquares

/-!
A nonempty carry slice supplies real coefficients in their original intervals.
Their weighted total bounds the largest width, leaving at most two consecutive
widths in the line estimate.
-/

namespace BinarySquares

/-- A feasible real total lies between half the largest squared scale and four times it. -/
private theorem width_total_limits {D I J B x u z w T : ℝ}
    (hD : 4 ≤ D) (hID : I ≤ D) (hJD : 2 * J ≤ D) (hBJ : B ≤ J)
    (hx : D ≤ 2 * x) (hx' : x < D) (hu : 0 ≤ u) (hu' : u < I)
    (hz : 0 ≤ z) (hz' : z < J) (hw : 0 ≤ w) (hw' : w < B)
    (hT : (D + 1) * x + (I + 1) * u + (J + 1) * z + (B + 1) * w = T) :
    D ^ 2 ≤ 2 * T ∧ T < 4 * D ^ 2 := by
  constructor
  · have hI := hu.trans hu'.le
    have hJ := hz.trans hz'.le
    have hB := hw.trans hw'.le
    have hrest : 0 ≤ (I + 1) * u + (J + 1) * z + (B + 1) * w := by positivity
    nlinarith only [hT, hrest, hx, hD, show 0 ≤ D by linarith]
  · calc
      T ≤ (D + 1) * (x + u + z + w) := by
        rw [← hT, mul_add, mul_add, mul_add]
        gcongr <;> linarith
      _ < (D + 1) * (3 * D) :=
        mul_lt_mul_of_pos_left (by linarith) (by linarith)
      _ < 4 * D ^ 2 := by nlinarith only [hD]

/-- A nonempty carry slice can only occur at a largest width within the active range. -/
private theorem width_feasible_scale {N m i j l : ℕ} {w t : ℤ}
    (hlj : l ≤ j) (hji : j ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j < m)
    (hw : w ∈ Finset.Ico ((2 : ℤ) ^ (l - 1)) (2 ^ l))
    (h : (Line.feasible (2 ^ m) (2 ^ i) (2 ^ j) (2 ^ (m - j) - 1) (2 ^ (i - j) - 1)
      (N - (2 ^ l + 1) * w) t).Nonempty) :
    4 ^ m ≤ 2 * N ∧ N < 4 * 4 ^ m := by
  obtain ⟨u, x, z, hx, hx', hu, hu', hz, hz', hs, ht⟩ := h
  push_cast at hx hx' hu hu' hz hz' hs ht
  have hscale (k : ℕ) (hk : j ≤ k) :
      (2 : ℝ) ^ k = (2 ^ (k - j) - 1 + 1) * 2 ^ j := by
    rw [sub_add_cancel, ← pow_add, Nat.sub_add_cancel hk]
  have htotal : ((2 : ℝ) ^ m + 1) * x + (2 ^ i + 1) * u + (2 ^ j + 1) * z +
      (2 ^ l + 1) * w = N := by
    rw [hscale m hjm.le, hscale i hji]
    linear_combination ((2 : ℝ) ^ j + 1) * hs + (2 : ℝ) ^ j * ht
  have pow_mono {p q : ℕ} (hpq : p ≤ q) : (2 : ℝ) ^ p ≤ 2 ^ q :=
    pow_le_pow_right₀ (by norm_num) hpq
  have hD : 4 ≤ (2 : ℝ) ^ m :=
    (show (4 : ℝ) = 2 ^ 2 by norm_num).trans_le (pow_mono (by omega))
  have hJD : 2 * (2 : ℝ) ^ j ≤ 2 ^ m := by rw [← pow_succ']; exact pow_mono hjm
  have hw₀ : (0 : ℤ) ≤ w := (by positivity : (0 : ℤ) ≤ 2 ^ (l - 1)).trans
    (Finset.mem_Ico.mp hw).1
  have hw' : (w : ℝ) < 2 ^ l := by exact_mod_cast (Finset.mem_Ico.mp hw).2
  have hu₀ : 0 ≤ u := by linarith only [hu, (by positivity : (0 : ℝ) ≤ 2 ^ i)]
  have hz₀ : 0 ≤ z := by linarith only [hz, (by positivity : (0 : ℝ) ≤ 2 ^ j)]
  obtain ⟨hlo, hhi⟩ := width_total_limits hD (pow_mono him) hJD (pow_mono hlj)
    hx hx' hu₀ hu' hz₀ hz' (by exact_mod_cast hw₀) hw' htotal
  rw [sq, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] at hlo hhi
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- The line estimate can be computed using only its active largest widths. -/
theorem line_support (N M : ℕ) :
    Line.estimateThrough N M =
      Line.weighted M (fun m i j l => (Line.placements m i j l).card)
        (fun m i j l =>
          if 4 ^ m ≤ 2 * N ∧ N < 4 * 4 ^ m then Line.patternTerm N m i j l else 0) := by
  classical
  unfold Line.estimateThrough Line.weighted
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun l hl => ?_
  dsimp only
  congr 1
  split
  · rfl
  next hactive =>
    have hlj := (Finset.mem_Icc.mp hl).2
    have ⟨hj₀, hjmax⟩ := Finset.mem_Icc.mp hj
    have hji := hjmax.trans (min_le_left _ _)
    have hjm : j < m := by omega
    have him := (Finset.mem_Icc.mp hi).2
    refine Finset.sum_eq_zero fun w hw => ?_
    refine Finset.sum_eq_zero fun t _ => ?_
    dsimp only [Line.lineTerm]
    exact ite_eq_right fun h => hactive (width_feasible_scale hlj hji him hj₀ hjm hw h.2)

/-- The active largest widths lie in an interval of two consecutive naturals. -/
theorem two_scales (N M : ℕ) :
    ((Finset.Icc 1 M).filter fun m => 4 ^ m ≤ 2 * N ∧ N < 4 * 4 ^ m).card ≤ 2 := by
  let s := (Finset.Icc 1 M).filter fun m => 4 ^ m ≤ 2 * N ∧ N < 4 * 4 ^ m
  change s.card ≤ 2
  by_cases h : s.Nonempty
  · let a := s.min' h
    have ha : a ∈ s := Finset.min'_mem _ _
    have ha_hi : N < 4 * 4 ^ a := (Finset.mem_filter.mp ha).2.2
    have hsub : s ⊆ Finset.Icc a (a + 1) := by
      intro b hb
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hb, ?_⟩
      have hb_lo : 4 ^ b ≤ 2 * N := (Finset.mem_filter.mp hb).2.1
      by_contra! hab
      have hpow := Nat.pow_le_pow_right (show 0 < (4 : ℕ) by decide)
        (show a + 2 ≤ b by omega)
      rw [pow_add, show (4 : ℕ) ^ 2 = 16 by decide] at hpow
      omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

open Filter Topology

/-- The width estimate approximates both mixed counts with vanishing relative error. -/
theorem mixed_limit :
    Tendsto (fun N => Line.estimateThrough N (cutoff N) / (mixedOrdered N).card) atTop (𝓝 1) ∧
    Tendsto (fun N => (Line.estimateThrough N (cutoff N) / 24) / (mixedSet N).card)
      atTop (𝓝 1) := by
  have herr (N : ℕ) := count_error N (cutoff N) (Nat.lt_pow_succ_log_self (by decide) _)
  have hb := (eventually_ge_atTop (2 ^ 36 : ℕ)).mono fun N hN => mixed_bounds N hN
  constructor
  · exact perm_relative_limit _ _ (hb.mono fun _ h => h.1.1) fun N => (herr N).1
  · refine perm_relative_limit _ _ (hb.mono fun _ h => h.2.1) fun N => ?_
    exact (herr N).2.trans (by gcongr; norm_num)

end BinarySquares

namespace BinarySquares

open scoped Classical
open Polynomial

/-- Shifted block coefficients, optionally in nondecreasing order. -/
noncomputable def blockBox (sorted : Bool) (h L : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset fun _ : Fin h => Finset.range L).filter fun f =>
    sorted = true → Monotone f

/-- The exponent records the sum of the shifted coefficients. -/
noncomputable def blockPoly (sorted : Bool) (h L : ℕ) : Polynomial ℤ :=
  ∑ f ∈ blockBox sorted h L, X ^ (∑ i, f i)

/-- Literal positive squares of one width and given total. -/
noncomputable def sameWidth (sorted : Bool) (h m n : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset fun _ : Fin h => Finset.range (n + 1)).filter fun f =>
    (∀ i, Positive (f i) ∧ blockWidth (f i) = m) ∧
      (∑ i, f i) = n ∧ (sorted = true → Monotone f)

/-- The possible shorter summands when three longest blocks have width m. -/
noncomputable def shortSet (N m : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun z =>
    (z = 0 ∨ Positive z) ∧ blockWidth z < m ∧ (2 ^ m + 1) ∣ N - z

/-- Evaluate the shifted polynomial at the required coefficient index. -/
noncomputable def blockCount (sorted : Bool) (h m n : ℕ) : ℕ :=
  let L := 2 ^ (m - 1)
  let s := n / (2 ^ m + 1)
  if (2 ^ m + 1) ∣ n ∧ h * L ≤ s then
    ((blockPoly sorted h L).coeff (s - h * L)).toNat
  else 0

/-- Use either all labelled tuples or only their sorted representatives. -/
noncomputable def fourSet (sorted : Bool) (N : ℕ) : Finset (Fin 4 → ℕ) :=
  if sorted then sortedFour N else allFour N

/-- Separate four equal widths from three equal widths and one shorter term. -/
noncomputable def exceptionalSum (sorted : Bool) (N : ℕ) (C : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  if N = 0 then 1 else
    ∑ m ∈ Finset.Icc 1 (cutoff N),
      (C 4 m N + (if sorted then 1 else 4) * ∑ z ∈ shortSet N m, C 3 m (N - z))

end BinarySquares

namespace BinarySquares

open Polynomial

/-- The ordered tuples give the product of independent choices at each position. -/
theorem block_ordered (h L : ℕ) :
    blockPoly false h L = (∑ i ∈ Finset.range L, (X : Polynomial ℤ) ^ i) ^ h := by
  classical
  rw [Finset.sum_pow']
  simp [blockPoly, blockBox, Finset.prod_pow_eq_pow_sum]

/-- Membership of a sorted box is the coordinate bound and monotonicity. -/
private theorem blockP_mem {h L : ℕ} {f : Fin h → ℕ} :
    f ∈ blockBox true h L ↔ (∀ i, f i < L) ∧ Monotone f := by
  simp [blockBox, Fintype.mem_piFinset]

/-- An empty tuple has weight one. -/
private theorem blockP_zero_h (L : ℕ) : blockPoly true 0 L = 1 := by
  classical
  have hbox : blockBox true 0 L = {fun _ => 0} := by
    ext f
    have hf : f = fun _ => 0 := funext fun i => i.elim0
    subst f
    simp [blockP_mem, Monotone]
  simp [blockPoly, hbox]

/-- A nonempty tuple cannot have entries in the empty range. -/
private theorem blockP_zero_L (h : ℕ) : blockPoly true (h + 1) 0 = 0 := by
  have hbox : blockBox true (h + 1) 0 = ∅ := by
    exact Finset.eq_empty_iff_forall_notMem.mpr fun _ hf =>
      Nat.not_lt_zero _ ((blockP_mem.mp hf).1 0)
  simp [blockPoly, hbox]

/-- Prepending a zero preserves monotonicity for a tuple of natural numbers. -/
private theorem blockP_cons_monotone {h : ℕ} {f : Fin h → ℕ} (hf : Monotone f) :
    Monotone (Fin.cons 0 f) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using fun hij : i ≤ j => hf hij

/-- Removing the leading zero gives a shorter tuple of the same weight. -/
private theorem blockP_leading_zero (h L : ℕ) :
    (∑ f ∈ (blockBox true (h + 1) (L + 1)).filter (fun f => f 0 = 0),
        (X : Polynomial ℤ) ^ (∑ i, f i)) = blockPoly true h (L + 1) := by
  classical
  unfold blockPoly
  symm
  refine Finset.sum_nbij' (fun f => Fin.cons 0 f) (fun f => Fin.tail f) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hb, hm⟩ := blockP_mem.mp hf
    refine Finset.mem_filter.mpr ⟨blockP_mem.mpr ⟨?_, blockP_cons_monotone hm⟩, by simp⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using hb i
  · intro f hf
    obtain ⟨hb, hm⟩ := blockP_mem.mp (Finset.mem_filter.mp hf).1
    exact blockP_mem.mpr ⟨fun i => hb i.succ, fun _ _ hij => hm (by simpa using hij)⟩
  · intro f _
    simp
  · intro f hf
    rw [← (Finset.mem_filter.mp hf).2, Fin.cons_self_tail]
  · intro f _
    rw [Fin.sum_univ_succ]
    simp

/-- Subtracting one at every position lowers the weight exponent by the tuple length. -/
private theorem blockP_positive (h L : ℕ) :
    (∑ f ∈ (blockBox true (h + 1) (L + 1)).filter (fun f => f 0 ≠ 0),
        (X : Polynomial ℤ) ^ (∑ i, f i)) =
      X ^ (h + 1) * blockPoly true (h + 1) L := by
  classical
  unfold blockPoly
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun f i => f i + 1) (fun f i => f i - 1) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hb, hm⟩ := blockP_mem.mp hf
    exact Finset.mem_filter.mpr
      ⟨blockP_mem.mpr ⟨fun i => Nat.succ_lt_succ (hb i), fun _ _ hij =>
        Nat.succ_le_succ (hm hij)⟩, by simp⟩
  · intro f hf
    obtain ⟨hf, h0⟩ := Finset.mem_filter.mp hf
    obtain ⟨hb, hm⟩ := blockP_mem.mp hf
    refine blockP_mem.mpr ⟨fun i => ?_, fun _ _ hij => Nat.sub_le_sub_right (hm hij) _⟩
    have hpos := hm (Fin.zero_le i)
    have hbound := hb i
    omega
  · intro f _
    funext i
    simp
  · intro f hf
    have ⟨hb, h0⟩ := Finset.mem_filter.mp hf
    have hm := (blockP_mem.mp hb).2
    funext i
    have hpos := hm (Fin.zero_le i)
    dsimp
    omega
  · intro f _
    rw [← pow_add, Finset.sum_add_distrib]
    simp [add_comm]

/-- Split sorted tuples by whether the first entry vanishes. -/
private theorem blockP_recurrence (h L : ℕ) :
    blockPoly true (h + 1) (L + 1) =
      blockPoly true h (L + 1) + X ^ (h + 1) * blockPoly true (h + 1) L := by
  classical
  conv_lhs =>
    unfold blockPoly
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun f => f 0 = 0)]
  rw [blockP_leading_zero, blockP_positive]

/-- The sorted tuples give the Gaussian polynomial identity with denominators cleared. -/
theorem block_sorted (h L : ℕ) :
    blockPoly true h L * (∏ i ∈ Finset.range h, (1 - X ^ (i + 1))) =
      ∏ i ∈ Finset.range h, (1 - X ^ (L + i)) := by
  induction h generalizing L with
  | zero => simp [blockP_zero_h]
  | succ h ih =>
    induction L with
    | zero =>
      rw [blockP_zero_L, zero_mul, Finset.prod_range_succ']
      simp
    | succ L iL =>
      have hL :
          (∏ i ∈ Finset.range (h + 1), (1 - (X : Polynomial ℤ) ^ (L + i))) =
            (∏ i ∈ Finset.range h, (1 - X ^ (L + 1 + i))) * (1 - X ^ L) := by
        rw [Finset.prod_range_succ']
        simp [Nat.add_left_comm, Nat.add_comm]
      have hLast : 1 - (X : Polynomial ℤ) ^ (h + 1) + X ^ (h + 1) * (1 - X ^ L) =
          1 - X ^ (L + 1 + h) := by
        rw [show L + 1 + h = (h + 1) + L by omega, pow_add]
        ring
      rw [blockP_recurrence, add_mul]
      nth_rw 1 [Finset.prod_range_succ]
      rw [← mul_assoc, mul_assoc (X ^ (h + 1)), ih, iL, hL]
      rw [mul_left_comm (X ^ (h + 1)), ← mul_add, hLast, Finset.prod_range_succ]

end BinarySquares

namespace BinarySquares

open scoped Classical
open Polynomial

/-- A coordinate of a natural-valued tuple is bounded by its sum. -/
private theorem splitEx_le_sum {h : ℕ} (f : Fin h → ℕ) (i : Fin h) :
    f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)

/-- The total already bounds every entry of a single-width tuple. -/
private theorem shiftEx_memSameWidth {sorted : Bool} {h m n : ℕ} {f : Fin h → ℕ} :
    f ∈ sameWidth sorted h m n ↔
      (∀ i, Positive (f i) ∧ blockWidth (f i) = m) ∧ (∑ i, f i) = n ∧
        (sorted = true → Monotone f) := by
  simp only [sameWidth, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range_succ_iff]
  exact ⟨And.right, fun h => ⟨fun i => h.2.1 ▸ splitEx_le_sum f i, h⟩⟩

/-- Membership in the coefficient box is pointwise boundedness and the optional sorting. -/
private theorem shiftEx_memBox {sorted : Bool} {h L : ℕ} {f : Fin h → ℕ} :
    f ∈ blockBox sorted h L ↔ (∀ i, f i < L) ∧ (sorted = true → Monotone f) := by
  simp only [blockBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]

/-- The polynomial coefficient counts the fibre of the coordinate sum. -/
private theorem shiftEx_coeff (sorted : Bool) (h L t : ℕ) :
    ((blockPoly sorted h L).coeff t).toNat =
      ((blockBox sorted h L).filter fun f => (∑ i, f i) = t).card := by
  have hsymm (f : Fin h → ℕ) : (t = ∑ i, f i) ↔ (∑ i, f i) = t := eq_comm
  simp only [blockPoly, finsetSum_coeff, coeff_X_pow, hsymm]
  rw [← Finset.sum_filter]
  simp

/-- Dividing by the width factor gives a coefficient in the original interval. -/
private theorem shiftEx_unshift {z m : ℕ} (hz : Positive z ∧ blockWidth z = m) :
    2 ^ (m - 1) ≤ z / (2 ^ m + 1) ∧ z / (2 ^ m + 1) < 2 ^ m ∧
      z = z / (2 ^ m + 1) * (2 ^ m + 1) := by
  have hlen := (coeff_spec (Or.inr hz.1)).1
  have hlo : 2 ^ (blockWidth z - 1) ≤ blockCoeff z :=
    (Nat.lt_digits_length_iff (by decide) _).1 (by
      rw [hlen]
      exact Nat.sub_lt (width_pos hz.1) (by decide))
  have hi := coeff_lt (Or.inr hz.1)
  have he := (coeff_spec (Or.inr hz.1)).2
  unfold blockCoeff at hlo hi he
  rw [hz.2] at hlo hi he
  exact ⟨hlo, hi, he⟩

/-- Shifting the common-width coefficients gives the required polynomial coefficient. -/
theorem same_width_count (sorted : Bool) (h m n : ℕ) (hm : 0 < m) :
    (sameWidth sorted h m n).card = blockCount sorted h m n := by
  let L : ℕ := 2 ^ (m - 1)
  let D : ℕ := 2 ^ m + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hpow : (2 : ℕ) ^ m = 2 * L := by
    dsimp [L]
    rw [← pow_succ', Nat.sub_add_cancel hm]
  let encode (g : Fin h → ℕ) (i : Fin h) := (L + g i) * D
  have hsum (g : Fin h → ℕ) : (∑ i, encode g i) = (h * L + ∑ i, g i) * D := by
    simp only [encode, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  -- Every square tuple gives a shifted tuple and determines the unshifted total.
  have recover (f : Fin h → ℕ) (hf : f ∈ sameWidth sorted h m n) :
      ∃ g ∈ blockBox sorted h L, encode g = f ∧ n = (h * L + ∑ i, g i) * D := by
    obtain ⟨hw, hn, hmono⟩ := shiftEx_memSameWidth.mp hf
    let g (i : Fin h) := f i / D - L
    have hu (i : Fin h) : L ≤ f i / D ∧ f i / D < 2 ^ m ∧ f i = f i / D * D :=
      shiftEx_unshift (hw i)
    have he : encode g = f := by
      funext i
      have hgi : L + g i = f i / D := Nat.add_sub_of_le (hu i).1
      simpa only [encode, hgi] using (hu i).2.2.symm
    refine ⟨g, shiftEx_memBox.mpr ⟨fun i => ?_, ?_⟩, he, ?_⟩
    · have ⟨hlo, hi, _⟩ := hu i
      rw [hpow] at hi
      dsimp only [g]
      omega
    · exact fun hs _ _ hij => Nat.sub_le_sub_right (Nat.div_le_div_right (hmono hs hij)) _
    · rw [← hsum, he, hn]
  change _ = if D ∣ n ∧ h * L ≤ n / D then
    ((blockPoly sorted h L).coeff (n / D - h * L)).toNat else 0
  by_cases hs : D ∣ n ∧ h * L ≤ n / D
  -- In the valid case, recover also gives surjectivity onto the square tuples.
  · rw [ite_eq_left hs, shiftEx_coeff]
    symm
    refine Finset.card_bij (fun g _ => encode g) ?_ ?_ ?_
    · intro g hg
      obtain ⟨hbox, ht⟩ := Finset.mem_filter.mp hg
      obtain ⟨hbound, hmono⟩ := shiftEx_memBox.mp hbox
      refine shiftEx_memSameWidth.mpr ⟨fun i => ?_, ?_, ?_⟩
      · apply width_atWidth.mp
        refine ⟨hm, (L + g i : ℕ), ?_, ?_, ?_⟩
        · exact_mod_cast (show L ≤ L + g i by omega)
        · exact_mod_cast (show L + g i < (2 : ℕ) ^ m by rw [hpow]; have := hbound i; omega)
        · exact_mod_cast (show encode g i = D * (L + g i) by simp [encode, mul_comm])
      · rw [hsum, ht, Nat.add_sub_of_le hs.2, Nat.div_mul_cancel hs.1]
      · exact fun htrue _ _ hij =>
          Nat.mul_le_mul_right D (Nat.add_le_add_left (hmono htrue hij) L)
    · intro g _ g' _ he
      funext i
      exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hD (congrFun he i))
    · intro f hf
      obtain ⟨g, hg, he, hn⟩ := recover f hf
      refine ⟨g, Finset.mem_filter.mpr ⟨hg, ?_⟩, he⟩
      rw [hn, Nat.mul_div_cancel _ hD]
      omega
  · rw [ite_eq_right hs, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨g, _, _, hn⟩ := recover f hf
    apply hs
    rw [hn, Nat.mul_div_cancel _ hD]
    exact ⟨dvd_mul_left _ _, Nat.le_add_right _ _⟩

/-- Test one residue candidate for each shorter width. -/
noncomputable def shortList (N m : ℕ) : Finset ℕ :=
  ((Finset.range m).image (shortCandidate N m)).filter fun z =>
    z ≤ N ∧ (z = 0 ∨ Positive z) ∧ blockWidth z < m ∧ (2 ^ m + 1) ∣ N - z

/-- The residue conditions on a shorter summand include the bound needed for subtraction. -/
private theorem shiftEx_memShort {N m z : ℕ} :
    z ∈ shortSet N m ↔
      z ≤ N ∧ (z = 0 ∨ Positive z) ∧ blockWidth z < m ∧ (2 ^ m + 1) ∣ N - z := by
  simp only [shortSet, Finset.mem_filter, Finset.mem_range_succ_iff]

/-- Scaling by the quotient of the two block sizes recovers the shorter coefficient. -/
private theorem shiftEx_shortCandidate_eq (N m : ℕ) :
    Set.LeftInvOn (shortCandidate N m) blockWidth ↑(shortSet N m) := by
  intro z hz
  obtain ⟨hN, hz, hj, hd⟩ := shiftEx_memShort.mp hz
  let j := blockWidth z
  let x := blockCoeff z
  let q := (2 : ℕ) ^ (m - j)
  change j < m at hj
  have hq : 1 < q := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : m - j ≠ 0)
  have hpow : q * 2 ^ j = 2 ^ m := by
    dsimp only [q]
    rw [← pow_add, Nat.sub_add_cancel hj.le]
  have hscale : q * (2 ^ j + 1) = (2 ^ m + 1) + (q - 1) := by
    rw [Nat.mul_add, Nat.mul_one, hpow]
    omega
  obtain ⟨b, hb⟩ := hd
  have hx : z = x * (2 ^ j + 1) := (coeff_spec hz).2
  have htotal : N = x * (2 ^ j + 1) + b * (2 ^ m + 1) := by
    rw [← hx, mul_comm b, ← hb]
    omega
  have hscaled : q * N = (q - 1) * x + (2 ^ m + 1) * (x + q * b) := by
    rw [htotal, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm q x, Nat.mul_assoc, hscale]
    ring
  have hrem : (q - 1) * x < 2 ^ m + 1 := by
    apply Nat.lt_succ_of_le
    exact (Nat.mul_le_mul (Nat.sub_le _ _) (coeff_lt hz).le).trans_eq hpow
  change (q * N % (2 ^ m + 1) / (q - 1)) * (2 ^ j + 1) = z
  rw [hscaled, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem, Nat.mul_comm (q - 1) x,
    Nat.mul_div_cancel _ (show 0 < q - 1 by omega)]
  exact hx.symm

/-- A shorter width admits at most one square congruent to the target. -/
theorem short_width_unique (N m : ℕ) : Set.InjOn blockWidth ↑(shortSet N m) := by
  exact (shiftEx_shortCandidate_eq N m).injOn

/-- There are at most as many admissible shorter squares as shorter widths. -/
theorem short_bound (N m : ℕ) : (shortSet N m).card ≤ m := by
  simpa only [Finset.card_range] using
    Finset.card_le_card_of_injOn (t := Finset.range m) blockWidth
      (fun z hz => Finset.mem_range.mpr (shiftEx_memShort.mp hz).2.2.1)
      (short_width_unique N m)

/-- Testing the residue candidates returns exactly the admissible shorter summands. -/
theorem short_list_eq (N m : ℕ) : shortList N m = shortSet N m := by
  ext z
  rw [shortList, Finset.mem_filter, ← shiftEx_memShort]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  exact Finset.mem_image.mpr ⟨blockWidth z, Finset.mem_range.mpr (shiftEx_memShort.mp hz).2.2.1,
    (shiftEx_shortCandidate_eq N m).eq hz⟩

end BinarySquares

namespace BinarySquares

open scoped Classical

/-- The four-entry sets share the literal summand and total conditions. -/
private theorem splitEx_mem_four {sorted : Bool} {N : ℕ} {f : Fin 4 → ℕ} :
    f ∈ fourSet sorted N ↔
      (∀ i, f i = 0 ∨ Positive (f i)) ∧ (∑ i, f i) = N ∧
        (sorted = true → Monotone f) := by
  have hall : f ∈ allFour N ↔ (∀ i, f i = 0 ∨ Positive (f i)) ∧ (∑ i, f i) = N := by
    simp only [allFour, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range_succ_iff,
      LiteralSquare, ← review_word]
    exact ⟨And.right, fun h => ⟨fun i => h.2 ▸ splitEx_le_sum f i, h⟩⟩
  cases sorted <;> simp [fourSet, sortedFour, hall, and_assoc]

/-- The greatest width among the four positions. -/
private def splitExTop (f : Fin 4 → ℕ) : ℕ :=
  Finset.univ.sup fun i => blockWidth (f i)

/-- A width equals the largest width exactly when it bounds all four and occurs. -/
private theorem splitEx_top_eq {f : Fin 4 → ℕ} {m : ℕ} :
    splitExTop f = m ↔ (∀ i, blockWidth (f i) ≤ m) ∧ ∃ i, blockWidth (f i) = m := by
  have hle (i : Fin 4) : blockWidth (f i) ≤ splitExTop f :=
    Finset.le_sup (f := fun j => blockWidth (f j)) (Finset.mem_univ i)
  constructor
  · intro he
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => blockWidth (f j))
    exact ⟨fun j => he ▸ hle j, i, hi.symm.trans he⟩
  · rintro ⟨hle', i, hi⟩
    exact le_antisymm (Finset.sup_le fun j _ => hle' j) (hi ▸ hle i)

/-- At least three blocks are longest exactly when at most one width lies below the maximum. -/
private theorem splitEx_top_test {f : Fin 4 → ℕ} {m : ℕ} :
    (3 ≤ longestCount f ∧ splitExTop f = m) ↔
      (∀ i, blockWidth (f i) ≤ m) ∧
        (∀ i j, blockWidth (f i) < m → blockWidth (f j) < m → i = j) := by
  have hcount (h : splitExTop f = m) :
      3 ≤ longestCount f ↔
        ∀ i j, blockWidth (f i) < m → blockWidth (f j) < m → i = j := by
    obtain ⟨hle, k, hk⟩ := splitEx_top_eq.mp h
    have he : longestCount f = (Finset.univ.filter fun i => ¬ blockWidth (f i) < m).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro i _
      change (∀ j, blockWidth (f j) ≤ blockWidth (f i)) ↔ ¬ blockWidth (f i) < m
      exact ⟨fun H => not_lt_of_ge (hk ▸ H k), fun H j => (hle j).trans (Nat.le_of_not_lt H)⟩
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin 4 => blockWidth (f i) < m)
    rw [Finset.card_univ, Fintype.card_fin, ← he] at hs
    have hc : 3 ≤ longestCount f ↔
        (Finset.univ.filter fun i => blockWidth (f i) < m).card ≤ 1 := by omega
    rw [hc, Finset.card_le_one]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun H i j hi hj => H i hi j hj, fun H i hi j hj => H i j hi hj⟩
  constructor
  · exact fun ⟨hc, hm⟩ => ⟨(splitEx_top_eq.mp hm).1, (hcount hm).mp hc⟩
  · rintro ⟨hle, hu⟩
    have hm : splitExTop f = m := by
      apply splitEx_top_eq.mpr
      refine ⟨hle, ?_⟩
      by_contra! hn
      have h01 := hu 0 1 (lt_of_le_of_ne (hle 0) (hn 0)) (lt_of_le_of_ne (hle 1) (hn 1))
      exact (by decide : (0 : Fin 4) ≠ 1) h01
    exact ⟨(hcount hm).mpr hu, hm⟩

/-- The exceptional fibre at largest width `m`. -/
private noncomputable def splitExCell (sorted : Bool) (N m : ℕ) : Finset (Fin 4 → ℕ) :=
  (fourSet sorted N).filter fun f => 3 ≤ longestCount f ∧ splitExTop f = m

/-- A literal square of positive width is positive. -/
private theorem splitEx_positive {x m : ℕ} (hm : 0 < m)
    (hx : x = 0 ∨ Positive x) (hwidth : blockWidth x = m) : Positive x := by
  rcases hx with rfl | hx
  · simp [blockWidth] at hwidth
    omega
  · exact hx

/-- In the ordered count any position may be short; in the sorted count only the first. -/
private def splitExPositions (sorted : Bool) : Finset (Fin 4) :=
  if sorted then {0} else Finset.univ

/-- The possible data for a fibre element with one shorter entry. -/
private noncomputable def splitExChoices (sorted : Bool) (N m : ℕ) :
    Finset (Fin 4 × (Σ _ : ℕ, Fin 3 → ℕ)) :=
  splitExPositions sorted ×ˢ
    (shortSet N m).sigma (fun z => sameWidth sorted 3 m (N - z))

/-- The three longest entries give the correct remaining total and divisibility test. -/
private theorem splitEx_remove {sorted : Bool} {N m : ℕ} (hm : 0 < m)
    {f : Fin 4 → ℕ} {p : Fin 4} (hf : f ∈ splitExCell sorted N m)
    (hp : blockWidth (f p) < m) :
    (p, ⟨f p, p.removeNth f⟩) ∈ splitExChoices sorted N m := by
  obtain ⟨hfour, htop⟩ := Finset.mem_filter.mp hf
  obtain ⟨hlit, hsum, hmono⟩ := splitEx_mem_four.mp hfour
  obtain ⟨hle, hu⟩ := splitEx_top_test.mp htop
  have hpos : p ∈ splitExPositions sorted := by
    by_cases hs : sorted = true
    · have h0 : blockWidth (f 0) < m := (width_mono (hmono hs (Fin.zero_le p))).trans_lt hp
      simpa [splitExPositions, hs] using hu p 0 hp h0
    · have hs' : sorted = false := Bool.eq_false_iff.mpr hs
      simp [splitExPositions, hs']
  have hlong (i : Fin 3) : Positive (f (p.succAbove i)) ∧ blockWidth (f (p.succAbove i)) = m := by
    have hi : ¬ blockWidth (f (p.succAbove i)) < m :=
      fun hi => Fin.succAbove_ne p i (hu _ _ hi hp)
    have he := le_antisymm (hle (p.succAbove i)) (Nat.le_of_not_lt hi)
    exact ⟨splitEx_positive hm (hlit _) he, he⟩
  have hrest : (∑ i, p.removeNth f i) = N - f p := by
    have he := (Fin.sum_univ_succAbove f p).symm.trans hsum
    change (∑ i : Fin 3, f (p.succAbove i)) = N - f p
    omega
  have hdvd : (2 ^ m + 1) ∣ N - f p := by
    rw [← hrest]
    apply Finset.dvd_sum
    intro i _
    change (2 ^ m + 1) ∣ f (p.succAbove i)
    rw [(coeff_spec (hlit (p.succAbove i))).2, (hlong i).2]
    exact dvd_mul_left _ _
  have hpN : f p ≤ N := hsum ▸ splitEx_le_sum f p
  refine Finset.mem_product.mpr ⟨hpos, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
  · exact shiftEx_memShort.mpr ⟨hpN, hlit p, hp, hdvd⟩
  · exact shiftEx_memSameWidth.mpr
      ⟨hlong, hrest, fun hs => (hmono hs).comp (Fin.strictMono_succAbove p).monotone⟩

/-- Inserting a legal short entry produces an exceptional tuple at the given width. -/
private theorem splitEx_insert {sorted : Bool} {N m : ℕ} {p : Fin 4}
    {z : ℕ} {g : Fin 3 → ℕ} (hx : (p, ⟨z, g⟩) ∈ splitExChoices sorted N m) :
    Fin.insertNth (α := fun _ => ℕ) p z g ∈
      (splitExCell sorted N m).filter (fun f => ¬ ∀ i, blockWidth (f i) = m) := by
  obtain ⟨hp, hzg⟩ := Finset.mem_product.mp hx
  obtain ⟨hz, hg⟩ := Finset.mem_sigma.mp hzg
  obtain ⟨hzN, hzlit, hzw, _⟩ := shiftEx_memShort.mp hz
  change g ∈ sameWidth sorted 3 m (N - z) at hg
  obtain ⟨hglit, hgsum, hgmono⟩ := shiftEx_memSameWidth.mp hg
  let f := Fin.insertNth (α := fun _ => ℕ) p z g
  have hfP : f p = z := Fin.insertNth_apply_same (α := fun _ => ℕ) p z g
  have hfG (i : Fin 3) : f (p.succAbove i) = g i :=
    Fin.insertNth_apply_succAbove (α := fun _ => ℕ) p z g i
  have hshort {i : Fin 4} (hi : blockWidth (f i) < m) : i = p := by
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
    · rfl
    · rw [hfG, (hglit j).2] at hi
      exact (Nat.lt_irrefl m hi).elim
  have hsum : (∑ i, f i) = N := by
    have hrest : (∑ i, f (p.succAbove i)) = ∑ i, g i :=
      Finset.sum_congr rfl fun i _ => hfG i
    rw [Fin.sum_univ_succAbove f p, hfP, hrest, hgsum]
    exact Nat.add_sub_of_le hzN
  have hmono (hs : sorted = true) : Monotone f := by
    have hp0 : p = 0 := by simpa [splitExPositions, hs] using hp
    have hz0 : z ≤ g 0 := by
      by_contra! h
      exact (not_le_of_gt (hzw.trans_eq (hglit 0).2.symm)) (width_mono h.le)
    subst p
    change Monotone (Fin.insertNth 0 z g)
    rw [Fin.insertNth_zero']
    apply Fin.monotone_iff_le_succ.mpr
    exact Fin.forall_fin_succ.mpr ⟨hz0, fun i => hgmono hs (Fin.castSucc_le_succ i)⟩
  have hentry (i : Fin 4) : (f i = 0 ∨ Positive (f i)) ∧ blockWidth (f i) ≤ m := by
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
    · rw [hfP]
      exact ⟨hzlit, hzw.le⟩
    · rw [hfG]
      exact ⟨Or.inr (hglit j).1, (hglit j).2.le⟩
  have hfour := splitEx_mem_four.mpr ⟨fun i => (hentry i).1, hsum, hmono⟩
  have hu : ∀ i j, blockWidth (f i) < m → blockWidth (f j) < m → i = j :=
    fun _ _ hi hj => (hshort hi).trans (hshort hj).symm
  have hcell : f ∈ splitExCell sorted N m :=
    Finset.mem_filter.mpr ⟨hfour, splitEx_top_test.mpr ⟨fun i => (hentry i).2, hu⟩⟩
  exact Finset.mem_filter.mpr ⟨hcell, fun ha => (Nat.ne_of_lt hzw) (hfP ▸ ha p)⟩

/-- The position of the short entry can be recovered from any legal insertion. -/
private theorem splitEx_insert_short {sorted : Bool} {N m : ℕ} {p : Fin 4}
    {z : ℕ} {g : Fin 3 → ℕ} (hx : (p, ⟨z, g⟩) ∈ splitExChoices sorted N m) :
    blockWidth ((Fin.insertNth (α := fun _ => ℕ) p z g) p) < m := by
  have hz := (Finset.mem_sigma.mp (Finset.mem_product.mp hx).2).1
  simpa only [Fin.insertNth_apply_same] using (Finset.mem_filter.mp hz).2.2.1

/-- Legal positions, short values and remaining tuples biject with the one-short fibre. -/
private theorem splitEx_short_card (sorted : Bool) (N m : ℕ) (hm : 0 < m) :
    ((splitExCell sorted N m).filter (fun f => ¬ ∀ i, blockWidth (f i) = m)).card =
      (if sorted then 1 else 4) * ∑ z ∈ shortSet N m, (sameWidth sorted 3 m (N - z)).card := by
  have hcard : (splitExChoices sorted N m).card =
      ((splitExCell sorted N m).filter fun f => ¬ ∀ i, blockWidth (f i) = m).card := by
    refine Finset.card_bij (fun x _ => Fin.insertNth (α := fun _ => ℕ) x.1 x.2.1 x.2.2) ?_ ?_ ?_
    · rintro ⟨p, z, g⟩ hx
      exact splitEx_insert hx
    · rintro ⟨p, z, g⟩ hx ⟨q, y, h⟩ hy he
      change Fin.insertNth (α := fun _ => ℕ) p z g = Fin.insertNth (α := fun _ => ℕ) q y h at he
      have hcell := (Finset.mem_filter.mp (splitEx_insert hx)).1
      have hu := (splitEx_top_test.mp (Finset.mem_filter.mp hcell).2).2
      have hp := splitEx_insert_short hx
      have hq := splitEx_insert_short hy
      rw [← he] at hq
      obtain rfl : p = q := hu _ _ hp hq
      obtain ⟨rfl, rfl⟩ := Fin.insertNth_inj.mp he
      rfl
    · intro f hf
      obtain ⟨hf, hne⟩ := Finset.mem_filter.mp hf
      have hle := (splitEx_top_test.mp (Finset.mem_filter.mp hf).2).1
      push Not at hne
      obtain ⟨p, hp⟩ := hne
      refine ⟨(p, ⟨f p, p.removeNth f⟩), splitEx_remove hm hf (lt_of_le_of_ne (hle p) hp), ?_⟩
      exact Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  rw [← hcard, splitExChoices, Finset.card_product, Finset.card_sigma]
  cases sorted <;> simp [splitExPositions]

/-- All four entries of width `m > 0` form the equal-width part of the fibre. -/
private theorem splitEx_same_fibre (sorted : Bool) (N m : ℕ) (hm : 0 < m) :
    (splitExCell sorted N m).filter (fun f => ∀ i, blockWidth (f i) = m) =
      sameWidth sorted 4 m N := by
  ext f
  simp only [splitExCell, Finset.mem_filter, splitEx_top_test, splitEx_mem_four,
    shiftEx_memSameWidth]
  constructor
  · rintro ⟨⟨⟨hlit, hsum, hmono⟩, _⟩, hw⟩
    exact ⟨fun i => ⟨splitEx_positive hm (hlit i) (hw i), hw i⟩, hsum, hmono⟩
  · rintro ⟨h, hsum, hmono⟩
    have hw (i : Fin 4) := (h i).2
    refine ⟨⟨⟨fun i => Or.inr (h i).1, hsum, hmono⟩, ?_⟩, hw⟩
    simp [hw]

/-- At total zero the only representation is the all-zero exceptional tuple. -/
private theorem splitEx_zero (sorted : Bool) : exceptional (fourSet sorted 0) = 1 := by
  have he : (fourSet sorted 0).filter (fun f => 3 ≤ longestCount f) = {fun _ => 0} := by
    ext f
    rw [Finset.mem_filter, splitEx_mem_four, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hs, _⟩, _⟩
      funext i
      have hi := splitEx_le_sum f i
      omega
    · rintro rfl
      simp [longestCount, Fintype.card_fin, monotone_const]
  rw [exceptional, he, Finset.card_singleton]

/-- Split positive totals by greatest width, then by the presence of a shorter entry. -/
theorem exceptional_split (sorted : Bool) (N : ℕ) :
    exceptional (fourSet sorted N) =
      exceptionalSum sorted N (fun h m n => (sameWidth sorted h m n).card) := by
  by_cases hN : N = 0
  · subst N
    simpa [exceptionalSum] using splitEx_zero sorted
  let s := (fourSet sorted N).filter fun f => 3 ≤ longestCount f
  have hmaps : (s : Set (Fin 4 → ℕ)).MapsTo splitExTop (Finset.Icc 1 (cutoff N)) := by
    intro f hf
    obtain ⟨hlit, hsum, _⟩ := splitEx_mem_four.mp (Finset.mem_filter.mp hf).1
    have hp : ∃ i, Positive (f i) := by
      by_contra! hn
      have he (i : Fin 4) : f i = 0 := (hlit i).resolve_right (hn i)
      simp [he] at hsum
      exact hN hsum.symm
    obtain ⟨i, hi⟩ := hp
    have hlo : blockWidth (f i) ≤ splitExTop f :=
      Finset.le_sup (f := fun j => blockWidth (f j)) (Finset.mem_univ i)
    have hup : splitExTop f ≤ cutoff N := by
      apply Finset.sup_le
      intro j _
      exact width_le_cutoff (Nat.lt_pow_succ_log_self (by decide) _) (hlit j)
        (hsum ▸ splitEx_le_sum f j)
    exact Finset.mem_Icc.mpr ⟨(width_pos hi).trans_le hlo, hup⟩
  rw [exceptionalSum, ite_eq_right hN]
  change s.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : 0 < m := (Finset.mem_Icc.mp hm).1
  change ((s.filter fun f => splitExTop f = m).card) = _
  have hcell : (s.filter fun f => splitExTop f = m) = splitExCell sorted N m := by
    simp [s, splitExCell, Finset.filter_filter]
  rw [hcell, ← Finset.card_filter_add_card_filter_not (fun f => ∀ i, blockWidth (f i) = m),
    splitEx_same_fibre sorted N m hm', splitEx_short_card sorted N m hm']

end BinarySquares

namespace BinarySquares

open Polynomial

/-- The numerator after bringing the geometric factors to a common period. -/
noncomputable def numerator (sorted : Bool) (h L : ℕ) : Polynomial ℤ :=
  if sorted then
    (∏ i ∈ Finset.range h, (1 - X ^ (L + i))) *
    ∏ i ∈ Finset.range h, ∑ j ∈ Finset.range (12 / (i + 1)), X ^ ((i + 1) * j)
  else (1 - X ^ L) ^ h

/-- For at most four entries, every sorted denominator factor expands to period twelve. -/
theorem block_numerator (sorted : Bool) (h L : ℕ) (hh : h ≤ 4) :
    blockPoly sorted h L * (1 - X ^ coeffPeriod sorted) ^ h = numerator sorted h L := by
  cases sorted
  · simp only [coeffPeriod, Bool.false_eq_true, ite_false, numerator, pow_one]
    rw [block_ordered, ← mul_pow, geom_sum_mul_neg]
  · have hprod : (1 - (X : Polynomial ℤ) ^ 12) ^ h =
        (∏ i ∈ Finset.range h, (1 - X ^ (i + 1))) *
        ∏ i ∈ Finset.range h, ∑ j ∈ Finset.range (12 / (i + 1)), X ^ ((i + 1) * j) := by
      rw [← Finset.prod_mul_distrib]
      calc
        _ = ∏ _i ∈ Finset.range h, (1 - (X : Polynomial ℤ) ^ 12) := by simp
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hd : (i + 1) * (12 / (i + 1)) = 12 := by
            have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases hs with rfl | rfl | rfl | rfl <;> decide
          simp only [pow_mul]
          rw [mul_comm, geom_sum_mul_neg, ← pow_mul, hd]
    simp only [coeffPeriod, ite_true, numerator]
    rw [hprod, ← mul_assoc, block_sorted]

end BinarySquares

namespace BinarySquares

open Polynomial

/-- The reciprocal contributes only in degrees that differ by a multiple of the period. -/
noncomputable def sparseCoeff (Q : Polynomial ℤ) (p h n : ℕ) : ℤ :=
  ∑ k ∈ Q.support, if k ≤ n ∧ p ∣ n - k then
    Q.coeff k * (Nat.choose (h - 1 + (n - k) / p) (h - 1) : ℤ) else 0

/-- Expand the inverse in powers of the period and sum the contributing monomials. -/
theorem sparse_coeff (P Q : Polynomial ℤ) (p h n : ℕ) (hp : 0 < p) (hh : 0 < h)
    (he : P * (1 - X ^ p) ^ h = Q) :
    P.coeff n = sparseCoeff Q p h n := by
  let E := PowerSeries.expand p hp.ne' (R := ℤ)
  let S := E (PowerSeries.invOneSubPow ℤ h).val
  have hInv : (1 - PowerSeries.X ^ p) ^ h * S = 1 := by
    have hu := (PowerSeries.invOneSubPow ℤ h).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at hu
    simpa only [S, E, map_mul, map_sub, map_pow, map_one, PowerSeries.expand_X] using
      congrArg E hu
  have hPQ : (P : PowerSeries ℤ) * (1 - PowerSeries.X ^ p) ^ h = (Q : PowerSeries ℤ) := by
    simpa only [map_mul, map_sub, map_pow, map_one, coeToPowerSeries.ringHom_apply, coe_X] using
      congrArg (coeToPowerSeries.ringHom (R := ℤ)) he
  have hP : (P : PowerSeries ℤ) = (Q : PowerSeries ℤ) * S := by
    rw [← hPQ, mul_assoc, hInv, mul_one]
  have hQ : (∑ k ∈ Q.support, PowerSeries.monomial k (Q.coeff k)) = (Q : PowerSeries ℤ) := by
    simpa only [Polynomial.sum_def, map_sum, coeToPowerSeries.ringHom_apply, coe_monomial] using
      congrArg (coeToPowerSeries.ringHom (R := ℤ)) Q.sum_monomial_eq
  rw [← coeff_coe, hP, ← hQ, Finset.sum_mul, map_sum, sparseCoeff]
  apply Finset.sum_congr rfl
  intro k _
  rw [PowerSeries.monomial_eq_C_mul_X_pow, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  by_cases hk : k ≤ n
  · simp only [hk, ite_true, true_and, S, E, PowerSeries.coeff_expand,
      PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ h hh,
      PowerSeries.coeff_mk]
    split_ifs <;> simp
  · simp [hk]

end BinarySquares

namespace BinarySquares

open Polynomial

/-- A single binomial has support in the two indicated degrees. -/
private theorem blockP_binomial_card (k : ℕ) :
    (1 - (X : Polynomial ℤ) ^ k).support.card ≤ 2 := by
  have hs : (1 - (X : Polynomial ℤ) ^ k).support ⊆ {0, k} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h
    exact (mem_support_iff.mp hi) (by simp [coeff_one, coeff_X_pow, h.1, h.2])
  exact (Finset.card_le_card hs).trans (by simpa using Finset.card_insert_le 0 {k})

/-- Each two-term factor at most doubles the support. -/
private theorem blockP_prod_card (f : ℕ → Polynomial ℤ) (hf : ∀ i, (f i).support.card ≤ 2)
    (h : ℕ) : (∏ i ∈ Finset.range h, f i).support.card ≤ 2 ^ h := by
  induction h with
  | zero =>
    have hOne : (1 : Polynomial ℤ).support = {0} := by
      simpa only [pow_zero] using (support_X_pow (R := ℤ) 0)
    simp [hOne]
  | succ h ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact card_support_mul_le.trans (Nat.mul_le_mul ih (hf h))

/-- All period-twelve geometric factors together have degree at most thirty-eight. -/
private theorem blockP_geom_degree (h : ℕ) (hh : h ≤ 4) :
    (∏ i ∈ Finset.range h,
      ∑ j ∈ Finset.range (12 / (i + 1)), (X : Polynomial ℤ) ^ ((i + 1) * j)).natDegree ≤ 38 := by
  let g (i : ℕ) := ∑ j ∈ Finset.range (12 / (i + 1)), (X : Polynomial ℤ) ^ ((i + 1) * j)
  change (∏ i ∈ Finset.range h, g i).natDegree ≤ _
  have hb : ∀ i ∈ Finset.range h, (g i).natDegree ≤ 11 - i := by
    intro i _
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_X_pow]
    have hle := (Nat.le_div_iff_mul_le (Nat.succ_pos i)).mp (Finset.mem_range.mp hj)
    rw [Nat.succ_mul, Nat.mul_comm j, Nat.succ_eq_add_one] at hle
    omega
  calc
    _ ≤ ∑ i ∈ Finset.range h, (g i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i ∈ Finset.range h, (11 - i) := Finset.sum_le_sum hb
    _ ≤ ∑ i ∈ Finset.range 4, (11 - i) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hh)
    _ = 38 := by decide

/-- The coefficient sum uses at most 624 numerator terms uniformly in the width. -/
theorem numerator_support (sorted : Bool) (h L : ℕ) (hh : h ≤ 4) :
    (numerator sorted h L).support.card ≤ 624 := by
  have h16 : 2 ^ h ≤ 16 := Nat.pow_le_pow_right (by decide) hh
  cases sorted
  · simp only [numerator, Bool.false_eq_true, ite_false]
    rw [← Finset.card_range (n := h), ← Finset.prod_const]
    exact (blockP_prod_card _ (fun _ => blockP_binomial_card L) h).trans (by omega)
  · simp only [numerator, ite_true]
    have hBin := blockP_prod_card (fun i => 1 - X ^ (L + i))
      (fun i => blockP_binomial_card (L + i)) h
    have hGeo := (card_supp_le_succ_natDegree _).trans
      (Nat.succ_le_succ (blockP_geom_degree h hh))
    exact card_support_mul_le.trans (Nat.mul_le_mul (hBin.trans h16) hGeo)

end BinarySquares

namespace BinarySquares

open scoped Classical
open Polynomial Filter Topology

/-- Compute a block count by summing the sparse numerator against the denominator series. -/
noncomputable def sparseBlockCount (sorted : Bool) (h m n : ℕ) : ℕ :=
  let L := 2 ^ (m - 1)
  let s := n / (2 ^ m + 1)
  if (2 ^ m + 1) ∣ n ∧ h * L ≤ s then
    (sparseCoeff (numerator sorted h L) (coeffPeriod sorted) h (s - h * L)).toNat
  else 0

/-- Sum the equal-width and one-shorter-width contributions using sparse coefficients. -/
noncomputable def shortExceptional (sorted : Bool) (N : ℕ) : ℕ :=
  if N = 0 then 1 else
    ∑ m ∈ Finset.Icc 1 (cutoff N),
      (sparseBlockCount sorted 4 m N +
        (if sorted then 1 else 4) * ∑ z ∈ shortList N m, sparseBlockCount sorted 3 m (N - z))

/-- Polynomial block counts give the exact exceptional contribution. -/
theorem exceptional_formula (sorted : Bool) (N : ℕ) :
    exceptional (fourSet sorted N) = exceptionalSum sorted N (blockCount sorted) := by
  rw [exceptional_split]
  unfold exceptionalSum
  split
  · rfl
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm₀ : 0 < m := (Finset.mem_Icc.mp hm).1
    simp only [same_width_count sorted _ m _ hm₀]

/-- For the required tuple sizes, sparse extraction agrees with ordinary extraction. -/
private theorem finalEx_sparseBlockCount_eq (sorted : Bool) (h m n : ℕ)
    (hpos : 0 < h) (hle : h ≤ 4) :
    sparseBlockCount sorted h m n = blockCount sorted h m n := by
  let L := (2 : ℕ) ^ (m - 1)
  let p := coeffPeriod sorted
  have hp : 0 < p := by cases sorted <;> decide
  have hcoeff := sparse_coeff _ _ p h (n / (2 ^ m + 1) - h * L) hp hpos
    (block_numerator sorted h L hle)
  simp only [sparseBlockCount, blockCount, ← hcoeff, L, p]

/-- Sparse extraction and the residue lookup preserve the exact exceptional count. -/
theorem short_exceptional_eq (sorted : Bool) (N : ℕ) :
    shortExceptional sorted N = exceptional (fourSet sorted N) := by
  rw [exceptional_formula]
  simp only [shortExceptional, exceptionalSum, short_list_eq,
    finalEx_sparseBlockCount_eq sorted 4 _ _ (by decide) (by decide),
    finalEx_sparseBlockCount_eq sorted 3 _ _ (by decide) (by decide)]

/-- Approximate the full count by adding the sparse exact count to the line estimate. -/
noncomputable def coefficientEstimate (sorted : Bool) (N : ℕ) : ℝ :=
  (shortExceptional sorted N : ℝ) +
    (if sorted then Line.estimateThrough N (cutoff N) / 24 else Line.estimateThrough N (cutoff N))

/-- Both new estimates agree with their respective literal estimates. -/
private theorem finalEx_estimates (N : ℕ) :
    coefficientEstimate false N = orderedEstimate N ∧
      coefficientEstimate true N = sortedEstimate N := by
  simp [coefficientEstimate, short_exceptional_eq, fourSet, orderedEstimate, sortedEstimate]

/-- The coefficient estimates satisfy the same explicit finite error bounds. -/
theorem coefficient_error (N : ℕ) :
    |((allFour N).card : ℝ) - coefficientEstimate false N| ≤ 480 * (cutoff N : ℝ) * 2 ^ cutoff N ∧
    |((sortedFour N).card : ℝ) - coefficientEstimate true N| ≤
      20 * (cutoff N : ℝ) * 2 ^ cutoff N := by
  simpa only [finalEx_estimates] using literal_error N

/-- The coefficient estimates divided by their corresponding counts tend to one. -/
theorem coefficient_limit :
    Tendsto (fun N => coefficientEstimate false N / (allFour N).card) atTop (𝓝 1) ∧
    Tendsto (fun N => coefficientEstimate true N / (sortedFour N).card) atTop (𝓝 1) := by
  simpa only [finalEx_estimates] using literal_limit

end BinarySquares

namespace BinarySquares

open scoped Classical

/-- A literal square of width at most `m` is below `4 ^ m`. -/
private theorem activeEx_lt_scale {z m : ℕ} (hz : z = 0 ∨ Positive z)
    (hm : blockWidth z ≤ m) : z < 4 ^ m := by
  have h := tie_scale_upper hz
  rw [sq, ← mul_pow] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) hm)

/-- A nonempty tuple of `h` longest entries has total below `h * 4 ^ m`. -/
private theorem activeEx_lt_total {sorted : Bool} {h m n : ℕ}
    (hh : 0 < h) {f : Fin h → ℕ} (hf : f ∈ sameWidth sorted h m n) :
    n < h * 4 ^ m := by
  obtain ⟨_, hwidth, hsum, _⟩ := Finset.mem_filter.mp hf
  have hne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty (g := fun _ : Fin h => 4 ^ m) hne
    (fun i _ => activeEx_lt_scale (Or.inr (hwidth i).1) (hwidth i).2.le)
  simpa [hsum] using hlt

/-- The sparse exceptional count only uses widths in its active scale interval. -/
theorem active_exceptional (sorted : Bool) (N : ℕ) :
    exceptional (fourSet sorted N) =
      if N = 0 then 1 else
        ∑ m ∈ (Finset.Icc 1 (cutoff N)).filter (fun m => 4 ^ m ≤ 2 * N ∧ N < 4 * 4 ^ m),
          (sparseBlockCount sorted 4 m N +
            (if sorted then 1 else 4) *
              ∑ z ∈ shortList N m, sparseBlockCount sorted 3 m (N - z)) := by
  rw [← short_exceptional_eq, shortExceptional]
  split
  · rfl
  rename_i hN
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hout => ?_
  obtain ⟨hmpos, hmcut⟩ := Finset.mem_Icc.mp hm
  have hlo : (4 : ℕ) ^ m ≤ 2 * N :=
    (Nat.pow_le_pow_right (by decide) hmcut).trans (Nat.pow_log_le_self 4 (by omega))
  have hhi : 4 * 4 ^ m ≤ N :=
    le_of_not_gt fun h => hout (Finset.mem_filter.mpr ⟨hm, hlo, h⟩)
  have hcard (h n : ℕ) (hh : 0 < h) (hle : h ≤ 4) (ht : h * 4 ^ m ≤ n) :
      sparseBlockCount sorted h m n = 0 := by
    rw [finalEx_sparseBlockCount_eq sorted h m n hh hle, ← same_width_count sorted h m n hmpos]
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun _ hf =>
      (not_lt_of_ge ht) (activeEx_lt_total hh hf))
  have hz (z : ℕ) (hmem : z ∈ shortList N m) : sparseBlockCount sorted 3 m (N - z) = 0 := by
    obtain ⟨_, _, hz, hzwidth, _⟩ := Finset.mem_filter.mp hmem
    have hzlt := activeEx_lt_scale hz hzwidth.le
    exact hcard 3 (N - z) (by decide) (by decide) (by omega)
  rw [hcard 4 N (by decide) (by decide) hhi, Finset.sum_eq_zero hz, mul_zero, add_zero]

end BinarySquares

namespace BinarySquares

open scoped Classical

/-- Two entries of positive width `m` already give a total of at least `4 ^ m`. -/
private theorem peakEx_total_ge {sorted : Bool} {h m n : ℕ}
    (hh : 2 ≤ h) (hm : 0 < m) {f : Fin h → ℕ} (hf : f ∈ sameWidth sorted h m n) :
    4 ^ m ≤ n := by
  obtain ⟨_, hwidth, hsum, _⟩ := Finset.mem_filter.mp hf
  let L : ℕ := 2 * (2 ^ (m - 1)) ^ 2
  have hentry (i : Fin h) : L ≤ f i :=
    smaller_scale_bound (Or.inr (hwidth i).1) ((hwidth i).2.symm ▸ Nat.sub_lt hm (by decide))
  have htotal : h * L ≤ n := by
    simpa [hsum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hentry i)
  have hpair := (Nat.mul_le_mul_right L hh).trans htotal
  dsimp only [L] at hpair
  rw [sq, ← mul_pow, ← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel hm] at hpair
  exact hpair

/-- For positive N, only width Nat.log 4 N can contribute to the correction. -/
theorem peak_exceptional (sorted : Bool) (N : ℕ) :
    exceptional (fourSet sorted N) =
      if N = 0 then 1 else if N < 4 then 0 else
        let m := Nat.log 4 N
        sparseBlockCount sorted 4 m N +
          (if sorted then 1 else 4) * ∑ z ∈ shortList N m, sparseBlockCount sorted 3 m (N - z) := by
  rw [active_exceptional sorted N]
  split
  · rfl
  rename_i hN
  let S := (Finset.Icc 1 (cutoff N)).filter fun m => 4 ^ m ≤ 2 * N ∧ N < 4 * 4 ^ m
  let term (m : ℕ) : ℕ := sparseBlockCount sorted 4 m N +
    (if sorted then 1 else 4) * ∑ z ∈ shortList N m, sparseBlockCount sorted 3 m (N - z)
  have hvanish (m : ℕ) (hm : m ∈ S) (hsmall : N < 4 ^ m) : term m = 0 := by
    have hmpos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hc (h n : ℕ) (hh : 2 ≤ h) (hle : h ≤ 4) (hn : n ≤ N) :
        sparseBlockCount sorted h m n = 0 := by
      rw [finalEx_sparseBlockCount_eq sorted h m n (by omega) hle,
        ← same_width_count sorted h m n hmpos]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun _ hf =>
        (not_lt_of_ge ((peakEx_total_ge hh hmpos hf).trans hn)) hsmall)
    have h3 (z : ℕ) (_ : z ∈ shortList N m) : sparseBlockCount sorted 3 m (N - z) = 0 :=
      hc 3 (N - z) (by decide) (by decide) (Nat.sub_le _ _)
    dsimp only [term]
    rw [hc 4 N (by decide) (by decide) le_rfl, Finset.sum_eq_zero h3, mul_zero, add_zero]
  change (∑ m ∈ S, term m) = if N < 4 then 0 else term (Nat.log 4 N)
  split
  · rename_i h4
    refine Finset.sum_eq_zero fun m hm => hvanish m hm ?_
    have hmpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    exact h4.trans_le (Nat.pow_le_pow_right (by decide) hmpos : (4 : ℕ) ^ 1 ≤ 4 ^ m)
  · rename_i h4
    have hmem : Nat.log 4 N ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · exact Nat.log_pos (by decide) (le_of_not_gt h4)
      · exact Nat.log_mono_right (by omega)
      · exact (Nat.pow_log_le_self 4 hN).trans (by omega)
      · rw [← pow_succ']
        exact Nat.lt_pow_succ_log_self (by decide) N
    refine Finset.sum_eq_single_of_mem _ hmem fun m hm hne => hvanish m hm ?_
    refine lt_of_not_ge fun hlo => hne (Nat.log_eq_of_pow_le_of_lt_pow hlo ?_).symm
    rw [pow_succ']
    exact (Finset.mem_filter.mp hm).2.2

end BinarySquares

#print axioms BinarySquares.line_family
#print axioms BinarySquares.split_family_mixed
#print axioms BinarySquares.split_family
#print axioms BinarySquares.positive_iff_digits
#print axioms BinarySquares.four_distinct_mixed_lower
#print axioms BinarySquares.four_distinct_lower
#print axioms BinarySquares.mixed_lower
#print axioms BinarySquares.mixed_upper_sharp
#print axioms BinarySquares.mixed_upper
#print axioms BinarySquares.mixed_order
#print axioms BinarySquares.mixed_bounds
#print axioms BinarySquares.review_word
#print axioms BinarySquares.review_longest
#print axioms BinarySquares.review_unordered_iff
#print axioms BinarySquares.review_perm
#print axioms BinarySquares.review_ordered_iff
#print axioms BinarySquares.review_counts
#print axioms BinarySquares.Line.ap_error
#print axioms BinarySquares.Line.slice_error
#print axioms BinarySquares.Line.mass_error
#print axioms BinarySquares.Line.pattern_error
#print axioms BinarySquares.Line.weighted_error
#print axioms BinarySquares.Line.placements_le
#print axioms BinarySquares.Line.labelled_card
#print axioms BinarySquares.Line.ordered_error
#print axioms BinarySquares.width_count
#print axioms BinarySquares.bad_bound
#print axioms BinarySquares.order_transfer
#print axioms BinarySquares.count_error
#print axioms BinarySquares.literal_error
#print axioms BinarySquares.literal_limit
#print axioms BinarySquares.line_support
#print axioms BinarySquares.two_scales
#print axioms BinarySquares.mixed_limit
#print axioms BinarySquares.block_ordered
#print axioms BinarySquares.block_sorted
#print axioms BinarySquares.same_width_count
#print axioms BinarySquares.short_width_unique
#print axioms BinarySquares.short_bound
#print axioms BinarySquares.short_list_eq
#print axioms BinarySquares.exceptional_split
#print axioms BinarySquares.block_numerator
#print axioms BinarySquares.sparse_coeff
#print axioms BinarySquares.numerator_support
#print axioms BinarySquares.exceptional_formula
#print axioms BinarySquares.short_exceptional_eq
#print axioms BinarySquares.coefficient_error
#print axioms BinarySquares.coefficient_limit
#print axioms BinarySquares.active_exceptional
#print axioms BinarySquares.peak_exceptional

/-!
# Arithmetic of the line evaluator for binary squares

Research directed by Baris Ari at BarisLabs. Codex agents developed the proofs.
Source question following Conjecture 14, MFCS 2018, p. 18:13.
The three Euclidean floor sums are classical. See the example in OI Wiki,
https://oi-wiki.org/math/number-theory/euclidean/ . Here both coefficients
may be signed and an empty sum is permitted.
-/

/-!
# Signed floor moments by Euclidean recursion

Separate the quotient parts of the slope and intercept. For the reduced parameters,
transpose the finite sum over indices and attained positive floor levels. Each level
has a tail of contributing indices whose first index is itself an affine floor value.
The resulting three tail moments use a strictly smaller denominator.
-/

namespace BinarySquares.Line

open Finset

/-- The sum, index-weighted sum, and square sum of the affine floor values. -/
def rawMoments (n : ℕ) (a b c : ℤ) : ℤ × ℤ × ℤ :=
  ((∑ i ∈ range n, (a * i + b) / c),
   (∑ i ∈ range n, (i : ℤ) * ((a * i + b) / c)),
   (∑ i ∈ range n, ((a * i + b) / c) ^ 2))

private theorem twice_sum_index (n : ℕ) :
    2 * (∑ i ∈ range n, (i : ℤ)) = n * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private theorem six_sum_index_square (n : ℕ) :
    6 * (∑ i ∈ range n, (i : ℤ) ^ 2) = n * ((n : ℤ) - 1) * (2 * n - 1 : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private theorem sum_index (n : ℕ) : (∑ i ∈ range n, (i : ℤ)) = indexSum n := by
  rw [indexSum, ← twice_sum_index, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

private theorem sum_index_square (n : ℕ) :
    (∑ i ∈ range n, (i : ℤ) ^ 2) = indexSquareSum n := by
  rw [indexSquareSum, ← six_sum_index_square, Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0)]

private theorem sum_odds (n : ℕ) : (∑ j ∈ range n, (2 * j + 1 : ℤ)) = (n : ℤ) ^ 2 := by
  rw [sum_add_distrib, ← mul_sum, twice_sum_index, sum_const, card_range, nsmul_eq_mul]
  ring

private theorem sum_ones (n : ℕ) : (∑ _i ∈ range n, (1 : ℤ)) = n := by simp

private theorem floor_split (a b c i : ℤ) (hc : c ≠ 0) :
    (a * i + b) / c = (a / c) * i + b / c + (a % c * i + b % c) / c := by
  have h : a * i + b = ((a / c) * i + b / c) * c + (a % c * i + b % c) := by
    rw [Int.emod_def a c, Int.emod_def b c]
    ring
  rw [h, Int.mul_add_ediv_right _ _ hc]

private theorem raw_split (n : ℕ) (a b c : ℤ) (hc : c ≠ 0) :
    rawMoments n a b c = restore n (a / c) (b / c) (rawMoments n (a % c) (b % c) c) := by
  let q := a / c
  let r := b / c
  let p (i : ℕ) := (a % c * i + b % c) / c
  have hf (i : ℕ) : (a * i + b) / c = q * i + r + p i := floor_split a b c i hc
  have hx (i : ℕ) : q * i + r + p i = p i + q * i + r * 1 := by ring
  have hy (i : ℕ) : (i : ℤ) * (q * i + r + p i) = i * p i + q * i ^ 2 + r * i := by ring
  have hz (i : ℕ) : (q * i + r + p i) ^ 2 =
      p i ^ 2 + q ^ 2 * i ^ 2 + (2 * q * r) * i + r ^ 2 * 1 +
        (2 * q) * (i * p i) + (2 * r) * p i := by ring
  simp only [rawMoments, restore, hf, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hx, sum_add_distrib, ← mul_sum, sum_index, sum_ones]
    rfl
  · simp only [hy, sum_add_distrib, ← mul_sum, sum_index_square, sum_index]
    rfl
  · simp only [hz, sum_add_distrib, ← mul_sum, sum_index_square, sum_index, sum_ones]
    rfl

private theorem slope_pos_of_topLevel_ne_zero (n : ℕ) {a b c : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b < c) (h : topLevel n a b c ≠ 0) : 0 < a := by
  by_contra! hle
  have ha0 : a = 0 := le_antisymm hle ha
  apply h
  simp [topLevel, ha0, Int.ediv_eq_zero_of_lt hb hb']

private theorem sum_layers (n h : ℕ) (height start : ℕ → ℕ)
    (hheight : ∀ i ∈ range n, height i ≤ h)
    (hstart : ∀ i ∈ range n, ∀ j ∈ range h, j < height i ↔ start j ≤ i)
    (weight : ℕ → ℕ → ℤ) :
    (∑ i ∈ range n, ∑ j ∈ range (height i), weight i j) =
      ∑ j ∈ range h, ∑ i ∈ range n, if start j ≤ i then weight i j else 0 := by
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_filter]
  have hhi := hheight i hi
  have hset : (range h).filter (fun j => start j ≤ i) = range (height i) := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, hij⟩
      exact (hstart i hi j (mem_range.mpr hj)).2 hij
    · intro hj
      have hjh : j < h := lt_of_lt_of_le hj hhi
      exact ⟨hjh, (hstart i hi j (mem_range.mpr hjh)).1 hj⟩
  rw [hset]

private theorem sum_tail (n k : ℕ) (hk : k ≤ n) (f : ℕ → ℤ) :
    (∑ i ∈ range n, if k ≤ i then f i else 0) =
      (∑ i ∈ range n, f i) - ∑ i ∈ range k, f i := by
  rw [← sum_filter]
  have hset : (range n).filter (fun i => k ≤ i) = range n \ range k := by
    ext i
    simp [not_lt]
  rw [hset, sum_sdiff_eq_sub (range_subset_range.mpr hk)]

private theorem threshold (a b c : ℤ) (i j : ℕ) (ha : 0 < a) (hc : 0 < c) :
    (j : ℤ) + 1 ≤ (a * i + b) / c ↔ (c * j + (c - b + a - 1)) / a ≤ i := by
  rw [Int.le_ediv_iff_mul_le hc, Int.ediv_le_iff_le_mul ha]
  constructor <;> intro h <;> linarith only [h]

private theorem transposed_sums (n h : ℕ) (height start : ℕ → ℕ)
    (hheight : ∀ i ∈ range n, height i ≤ h)
    (hstart : ∀ i ∈ range n, ∀ j ∈ range h, j < height i ↔ start j ≤ i)
    (hbound : ∀ j ∈ range h, start j ≤ n) :
    ((∑ i ∈ range n, (height i : ℤ)), (∑ i ∈ range n, (i : ℤ) * height i),
      (∑ i ∈ range n, (height i : ℤ) ^ 2)) =
    transposeMoments n h
      ((∑ j ∈ range h, (start j : ℤ)), (∑ j ∈ range h, (j : ℤ) * start j),
        (∑ j ∈ range h, (start j : ℤ) ^ 2)) := by
  have layers (w : ℕ → ℕ → ℤ) :
      (∑ i ∈ range n, ∑ j ∈ range (height i), w i j) =
        ∑ j ∈ range h, ((∑ i ∈ range n, w i j) - ∑ i ∈ range (start j), w i j) := by
    rw [sum_layers n h height start hheight hstart w]
    exact sum_congr rfl fun j hj => sum_tail n (start j) (hbound j hj) (fun i => w i j)
  have hx := layers (fun _ _ => 1)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hx
  rw [mul_comm (h : ℤ)] at hx
  have hy := layers (fun i _ => i)
  simp only [sum_index, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hy
  rw [mul_comm (h : ℤ)] at hy
  have hz : (∑ i ∈ range n, (height i : ℤ) ^ 2) =
      n * (h : ℤ) ^ 2 - 2 * (∑ j ∈ range h, (j : ℤ) * start j) -
        ∑ j ∈ range h, (start j : ℤ) := by
    calc
      _ = ∑ i ∈ range n, ∑ j ∈ range (height i), (2 * j + 1 : ℤ) := by simp only [sum_odds]
      _ = ∑ j ∈ range h, ((n : ℤ) * (2 * j + 1) - (2 * (j * start j) + start j)) := by
        rw [layers (fun _ j => 2 * j + 1)]
        refine sum_congr rfl fun j _ => ?_
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, sum_odds, sum_add_distrib, ← mul_sum]
        ring
  have hd :
      2 * (∑ j ∈ range h, indexSum (start j)) =
        (∑ j ∈ range h, (start j : ℤ) ^ 2) - ∑ j ∈ range h, (start j : ℤ) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_index, twice_sum_index]
    ring
  rw [transposeMoments, ← hd, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  rw [hx, ← hy, hz]
  simp only [mul_comm (height _ : ℤ)]

private theorem reduced_transpose (n : ℕ) (a b c : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b < c) (hc : 0 < c) :
    let h := topLevel n a b c
    rawMoments n a b c =
      if h = 0 then (0, 0, 0) else
        transposeMoments n h (rawMoments h c (c - b + a - 1) a) := by
  let h := topLevel n a b c
  let P (i : ℕ) : ℤ := (a * i + b) / c
  let m (i : ℕ) : ℕ := (P i).toNat
  have hmcast (i : ℕ) : (m i : ℤ) = P i := Int.toNat_of_nonneg <|
    Int.ediv_nonneg (add_nonneg (mul_nonneg ha (Int.natCast_nonneg i)) hb) hc.le
  have hmh (i : ℕ) (hi : i ∈ range n) : m i ≤ h := by
    have hin := mem_range.mp hi
    have hilast : (i : ℤ) ≤ ↑(n - 1) := by omega
    dsimp only [h, topLevel, m, P]
    rw [ite_eq_right (by omega : n ≠ 0)]
    exact Int.toNat_le_toNat (Int.ediv_le_ediv hc
      (add_le_add_left (mul_le_mul_of_nonneg_left hilast ha) b))
  change ((∑ i ∈ range n, P i), (∑ i ∈ range n, (i : ℤ) * P i),
    (∑ i ∈ range n, (P i) ^ 2)) = if h = 0 then (0, 0, 0) else _
  by_cases hzero : h = 0
  · rw [ite_eq_left hzero]
    have hP (i : ℕ) (hi : i ∈ range n) : P i = 0 := by
      have := hmh i hi
      rw [← hmcast]
      omega
    simp only [Prod.mk.injEq]
    refine ⟨sum_eq_zero ?_, sum_eq_zero ?_, sum_eq_zero ?_⟩ <;>
      (intro i hi; simp [hP i hi])
  · rw [ite_eq_right hzero]
    have hn : n ≠ 0 := fun hn => hzero (by simp [h, topLevel, hn])
    have hap := slope_pos_of_topLevel_ne_zero n ha hb hb' hzero
    let K (j : ℕ) : ℤ := (c * j + (c - b + a - 1)) / a
    let k (j : ℕ) : ℕ := (K j).toNat
    have hkcast (j : ℕ) : (k j : ℤ) = K j := by
      apply Int.toNat_of_nonneg
      apply Int.ediv_nonneg _ hap.le
      have hj := mul_nonneg hc.le (Int.natCast_nonneg j)
      linarith
    have hlevel (i j : ℕ) : j < m i ↔ k j ≤ i := by
      rw [← Int.ofNat_lt, ← Int.ofNat_le, hmcast, hkcast]
      exact Int.add_one_le_iff.symm.trans (threshold a b c i j hap hc)
    have hh : h = m (n - 1) := by simp [h, topLevel, m, P, hn]
    have hk (j : ℕ) (hj : j ∈ range h) : k j < n := by
      have hjh := mem_range.mp hj
      rw [hh, hlevel] at hjh
      omega
    calc
      _ = ((∑ i ∈ range n, (m i : ℤ)), (∑ i ∈ range n, (i : ℤ) * m i),
          (∑ i ∈ range n, (m i : ℤ) ^ 2)) := by simp only [hmcast]
      _ = transposeMoments n h ((∑ j ∈ range h, (k j : ℤ)),
          (∑ j ∈ range h, (j : ℤ) * k j), (∑ j ∈ range h, (k j : ℤ) ^ 2)) :=
        transposed_sums n h m k hmh (fun i _ j _ => hlevel i j) (fun j hj => (hk j hj).le)
      _ = _ := by simp only [hkcast]; rfl

/-- The recursion computes all three floor moments for every positive denominator. -/
theorem fastMoments_eq (n : ℕ) (a b c : ℤ) (hc : 0 < c) :
    fastMoments n a b c = rawMoments n a b c := by
  rw [fastMoments, dite_eq_left hc, raw_split n a b c hc.ne']
  have ha := Int.emod_nonneg a hc.ne'
  have hb := Int.emod_nonneg b hc.ne'
  have hb' := Int.emod_lt_of_pos b hc
  rw [reduced_transpose n _ _ _ ha hb hb' hc]
  by_cases hz : topLevel n (a % c) (b % c) c = 0
  · simp only [ite_eq_left hz]
  · have hap := slope_pos_of_topLevel_ne_zero n ha hb hb' hz
    simp only [ite_eq_right hz, fastMoments_eq _ _ _ _ hap]
termination_by c.toNat
decreasing_by
  exact (Int.toNat_lt_toNat hc).2 (Int.emod_lt_of_pos a hc)

/-!
# Affine lattice strip sums

For each integer horizontal coordinate, telescope the affine weight between the
two vertical endpoints. Each endpoint contributes only the floor, its product
with the horizontal index, and its square. The two endpoint sums give the strip
sum, with exact division by two even for signed coordinates.
If an ordered fibre contains no integers, the two prefix endpoints coincide.
-/

attribute [-instance] Int.instConditionallyCompleteLinearOrder in
/-- The integers from the ceiling of `lower/d` through the floor of `upper/e`. -/
def stripInterval (lower upper d e : ℤ) : Finset ℤ :=
  Ioc ((lower - 1) / d) (upper / e)

/-- Membership in the vertical interval is equivalent to the two affine inequalities. -/
theorem mem_stripInterval {lower upper d e s : ℤ} (hd : 0 < d) (he : 0 < e) :
    s ∈ stripInterval lower upper d e ↔ lower ≤ s * d ∧ s * e ≤ upper := by
  rw [stripInterval, mem_Ioc, Int.ediv_lt_iff_lt_mul hd, Int.le_ediv_iff_mul_le he]
  omega

private theorem prefix_endpoints_le {lower upper d e : ℤ}
    (hd : 0 < d) (he : 0 < e) (h : lower * e ≤ upper * d) :
    (lower - 1) / d ≤ upper / e := by
  rw [Int.le_ediv_iff_mul_le he]
  apply Int.le_of_mul_le_mul_right _ hd
  calc
    (lower - 1) / d * e * d = ((lower - 1) / d * d) * e := by ring
    _ ≤ (lower - 1) * e :=
      Int.mul_le_mul_of_nonneg_right (Int.ediv_mul_le _ hd.ne') he.le
    _ ≤ lower * e := Int.mul_le_mul_of_nonneg_right (by omega) he.le
    _ ≤ upper * d := h

private theorem sum_Ioc_step (f : ℤ → ℤ) {lo hi : ℤ} (h : lo ≤ hi) :
    (∑ s ∈ Ioc lo hi, (f s - f (s - 1))) = f hi - f lo := by
  rw [Int.Ioc_eq_finset_map, sum_map]
  let m := (hi - lo).toNat
  have hm : (m : ℤ) = hi - lo := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have hshift (i : ℕ) : lo + 1 + i = lo + (↑(i + 1) : ℤ) := by omega
  have hprev (i : ℕ) : lo + (↑(i + 1) : ℤ) - 1 = lo + i := by omega
  change (∑ i ∈ range m, (f (lo + 1 + i) - f (lo + 1 + i - 1))) = _
  simp only [hprev, hshift]
  rw [sum_range_sub (fun i : ℕ => f (lo + i)) m, hm]
  simp [show lo + (hi - lo) = hi by omega]

private theorem two_dvd_sq_add (t : ℤ) : 2 ∣ t ^ 2 + t := by
  rw [show t ^ 2 + t = t * (t + 1) by ring]
  exact Int.two_dvd_mul_add_one t

private theorem triangle_step (t : ℤ) :
    (t ^ 2 + t) / 2 - ((t - 1) ^ 2 + (t - 1)) / 2 = t := by
  rw [show t ^ 2 + t = t * 2 + ((t - 1) ^ 2 + (t - 1)) by ring,
    Int.mul_add_ediv_right _ _ (by decide), add_sub_cancel_right]

private theorem sum_Ioc_affine (K B : ℤ) {lo hi : ℤ} (h : lo ≤ hi) :
    (∑ s ∈ Ioc lo hi, (K + B * s)) =
      (K * hi + B * ((hi ^ 2 + hi) / 2)) - (K * lo + B * ((lo ^ 2 + lo) / 2)) := by
  let f (s : ℤ) := K * s + B * ((s ^ 2 + s) / 2)
  change _ = f hi - f lo
  rw [← sum_Ioc_step f h]
  refine sum_congr rfl fun s _ => ?_
  dsimp only [f]
  calc
    _ = K + B * ((s ^ 2 + s) / 2 - ((s - 1) ^ 2 + (s - 1)) / 2) := by
      rw [triangle_step]
    _ = _ := by ring

private theorem sum_floor_prefix (n : ℕ) (a b c A B C start : ℤ) :
    let p (i : ℕ) := (a * i + b) / c
    (∑ i ∈ range n,
      ((A * (start + i) + C) * p i + B * ((p i ^ 2 + p i) / 2))) =
      stripPrefix A B C start (rawMoments n a b c) := by
  intro p
  have htri : (∑ i ∈ range n, (p i ^ 2 + p i) / 2) =
      ((∑ i ∈ range n, p i ^ 2) + (∑ i ∈ range n, p i)) / 2 := by
    rw [← sum_add_distrib, Int.sum_div]
    exact fun i _ => two_dvd_sq_add (p i)
  dsimp only [stripPrefix, rawMoments]
  rw [sum_add_distrib, ← mul_sum _ _ B, htri]
  congr 1
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Sum the affine weight on an ordered strip using the upper and lower endpoint moments. -/
theorem strip_sum (n : ℕ) (start u v d w x e A B C : ℤ)
    (hd : 0 < d) (he : 0 < e)
    (h : ∀ i ∈ range n, (u * (start + i) + v) * e ≤ (w * (start + i) + x) * d) :
    (∑ i ∈ range n, ∑ s ∈ stripInterval (u * (start + i) + v) (w * (start + i) + x) d e,
      (A * (start + i) + B * s + C)) =
      stripPrefix A B C start (rawMoments n w (w * start + x) e) -
        stripPrefix A B C start (rawMoments n u (u * start + v - 1) d) := by
  rw [← sum_floor_prefix, ← sum_floor_prefix, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  let r : ℤ := start + i
  have hlo : u * r + v - 1 = u * i + (u * start + v - 1) := by dsimp [r]; ring
  have hhi : w * r + x = w * i + (w * start + x) := by dsimp [r]; ring
  change (∑ s ∈ Ioc ((u * r + v - 1) / d) ((w * r + x) / e), (A * r + B * s + C)) = _
  simp only [← hlo, ← hhi]
  calc
    _ = ∑ s ∈ Ioc ((u * r + v - 1) / d) ((w * r + x) / e), (A * r + C + B * s) :=
      sum_congr rfl fun s _ => by ring
    _ = _ := sum_Ioc_affine (A * r + C) B (prefix_endpoints_le hd he (h i hi))

/-!
# The carry congruence in the four-square line sum

First solve for the shortest coefficient modulo the gcd of the carry coefficient
and the original modulus. Dividing by that gcd gives a second congruence whose
target is affine in the first progression parameter.

The line calculator uses `A = B + 1` and `C = J + 1`.
-/

private theorem carryInv_mul {a m : ℤ} (ha : Int.gcd a m = 1) :
    a * carryInv a m ≡ 1 [ZMOD m] := by
  refine ((Int.mod_modEq (Int.gcdA a m) m).mul_left a).trans ?_
  apply Int.modEq_iff_dvd.mpr
  have h := Int.gcd_eq_gcd_ab a m
  rw [ha] at h
  change 1 = _ at h
  exact ⟨Int.gcdB a m, by omega⟩

private theorem solve_unit {a m n x : ℤ} (ha : Int.gcd a m = 1) :
    m ∣ n - a * x ↔ carryInv a m * n ≡ x [ZMOD m] := by
  have hinv := carryInv_mul ha
  constructor
  · intro hx
    calc
      carryInv a m * n ≡ carryInv a m * (a * x) [ZMOD m] :=
        (Int.modEq_iff_dvd.mpr hx).symm.mul_left _
      _ = (a * carryInv a m) * x := by ring
      _ ≡ x [ZMOD m] := by simpa using hinv.mul_right x
  · intro hx
    apply Int.modEq_iff_dvd.mp
    calc
      a * x ≡ a * (carryInv a m * n) [ZMOD m] := hx.symm.mul_left a
      _ = (a * carryInv a m) * n := by ring
      _ ≡ n [ZMOD m] := by simpa using hinv.mul_right n

/-- The inverse used in the carry progression is the canonical residue, also for modulus one. -/
theorem carry_inverse {a m : ℤ} (hm : 0 < m) (ha : Int.gcd a m = 1) :
    (0 ≤ carryInv a m ∧ carryInv a m < m ∧ a * carryInv a m ≡ 1 [ZMOD m]) ∧
      ∀ z : ℤ, 0 ≤ z → z < m → (a * z ≡ 1 [ZMOD m]) → z = carryInv a m := by
  refine ⟨⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, carryInv_mul ha⟩, ?_⟩
  intro z hz₀ hzm hz
  have h := (solve_unit ha).mp hz.dvd
  simpa [Int.ModEq, carryInv, Int.emod_eq_of_lt hz₀ hzm] using h.symm

private theorem reduce_dvd {a b n x : ℤ} (hb : b ≠ 0) (hn : (Int.gcd a b : ℤ) ∣ n) :
    b ∣ n - a * x ↔ b / Int.gcd a b ∣ n / Int.gcd a b - (a / Int.gcd a b) * x := by
  let d : ℤ := Int.gcd a b
  have hd : d ≠ 0 := (Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right a hb)).ne'
  change b ∣ n - a * x ↔ b / d ∣ n / d - (a / d) * x
  have hb' : d * (b / d) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have ha' : d * (a / d) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hn' : d * (n / d) = n := Int.mul_ediv_cancel' hn
  calc
    b ∣ n - a * x ↔ d * (b / d) ∣ d * (n / d - (a / d) * x) := by
      rw [hb', mul_sub, ← mul_assoc, hn', ha']
    _ ↔ _ := Int.mul_dvd_mul_iff_left hd

private theorem carry_first_dvd {N A C g w t : ℤ} (h : g ∣ N - A * w - C * t) :
    (Int.gcd C g : ℤ) ∣ N - A * w := by
  have h' := Int.dvd_add ((Int.gcd_dvd_right C g).trans h)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_left C g) t)
  simpa using h'

/-- Every carry pair passes the divisibility test used to initialise the two progressions. -/
theorem carry_pairs_dvd {N A C g w t : ℤ} (h : g ∣ N - A * w - C * t) :
    (Int.gcd A (Int.gcd C g) : ℤ) ∣ N := by
  have h' := Int.dvd_add ((Int.gcd_dvd_right A (Int.gcd C g)).trans (carry_first_dvd h))
    (dvd_mul_of_dvd_left (Int.gcd_dvd_left A (Int.gcd C g)) w)
  simpa using h'

/-- The carry congruence has exactly the ordered integer parameters in the line calculator. -/
theorem carry_pairs {N A C g w t : ℤ} (hg : 0 < g) (hN : (Int.gcd A (Int.gcd C g) : ℤ) ∣ N) :
    let d : ℤ := Int.gcd C g
    let e : ℤ := Int.gcd A d
    let q := d / e
    let m := g / d
    let w0 := ((N / e) * carryInv (A / e) q) % q
    let inv := carryInv (C / d) m
    let t0 := (inv * ((N - A * w0) / d)) % m
    let p := (-inv * (A / e)) % m
    g ∣ N - A * w - C * t ↔
      ∃! rs : ℤ × ℤ, w = w0 + q * rs.1 ∧ t = t0 + p * rs.1 + m * rs.2 := by
  intro d e q m w0 inv t0 p
  have hdN := Int.gcd_pos_of_ne_zero_right C hg.ne'
  have hd : 0 < d := Int.natCast_pos.mpr hdN
  have he : 0 < e := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right A hd.ne')
  have hqMul : e * q = d := Int.mul_ediv_cancel' (Int.gcd_dvd_right A d)
  have hmMul : d * m = g := Int.mul_ediv_cancel' (Int.gcd_dvd_right C g)
  have hq : 0 < q := Int.pos_of_mul_pos_right (by simpa only [hqMul] using hd) he
  have hm : 0 < m := Int.pos_of_mul_pos_right (by simpa only [hmMul] using hg) hd
  have hfirst (v : ℤ) : d ∣ N - A * v ↔ ∃ r : ℤ, v = w0 + q * r := by
    have hcop : Int.gcd (A / e) q = 1 := Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right hd.ne'
    rw [reduce_dvd hd.ne' hN, solve_unit hcop, ← Int.modEq_iff_add_fac]
    have hshift : w0 ≡ carryInv (A / e) q * (N / e) [ZMOD q] := by
      dsimp [w0]
      rw [mul_comm (N / e)]
      exact Int.mod_modEq _ _
    exact ⟨hshift.trans, hshift.symm.trans⟩
  have hsecond (r : ℤ) (hw : w = w0 + q * r) :
      g ∣ N - A * w - C * t ↔ ∃ s : ℤ, t = t0 + p * r + m * s := by
    have hn := (hfirst w).mpr ⟨r, hw⟩
    have hcop : Int.gcd (C / d) m = 1 := Int.gcd_ediv_gcd_ediv_gcd hdN
    have hA : e * (A / e) = A := Int.mul_ediv_cancel' (Int.gcd_dvd_left A d)
    have hstep : A * q = (A / e) * d := by
      rw [← hqMul, mul_left_comm (A / e), ← mul_assoc, hA]
    have hdiv : (N - A * w) / d = (N - A * w0) / d - (A / e) * r := by
      rw [hw, mul_add, ← sub_sub, ← mul_assoc, hstep, mul_right_comm (A / e),
        Int.sub_mul_ediv_right _ _ hd.ne']
    have hbase : t0 + p * r ≡ inv * ((N - A * w) / d) [ZMOD m] := by
      rw [hdiv]
      calc
        t0 + p * r ≡ inv * ((N - A * w0) / d) + (-inv * (A / e)) * r [ZMOD m] :=
          (Int.mod_modEq _ _).add ((Int.mod_modEq _ _).mul_right r)
        _ = inv * ((N - A * w0) / d - (A / e) * r) := by ring
    rw [reduce_dvd hg.ne' hn, solve_unit hcop, ← Int.modEq_iff_add_fac]
    exact ⟨hbase.trans, hbase.symm.trans⟩
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (hfirst w).mp (carry_first_dvd h)
    obtain ⟨s, hs⟩ := (hsecond r hr).mp h
    refine ⟨(r, s), ⟨hr, hs⟩, ?_⟩
    rintro ⟨r', s'⟩ ⟨hr', hs'⟩
    have hrEq : r' = r := mul_left_cancel₀ hq.ne' (add_left_cancel (hr'.symm.trans hr))
    subst r'
    have hsEq : s' = s := mul_left_cancel₀ hm.ne' (add_left_cancel (hs'.symm.trans hs))
    rw [hsEq]
  · rintro ⟨⟨r, s⟩, ⟨hr, hs⟩, _⟩
    exact (hsecond r hr).mpr ⟨s, hs⟩

/-!
# Trim the integer row interval of an affine strip

An inequality `a * r + c ≥ 0` raises the lower endpoint to `-(c / a)`
if `a > 0`, or lowers the upper endpoint to `c / (-a)` if `a < 0`.
A constant negative inequality gives the empty interval. The clipped rows
can then be indexed by their offset from the lower endpoint.
-/

private theorem mem_trimRowStep (lo hi r a c : ℤ) :
    r ∈ Icc (trimRowStep lo hi a c).1 (trimRowStep lo hi a c).2 ↔
      r ∈ Icc lo hi ∧ 0 ≤ a * r + c := by
  by_cases ha : 0 < a
  · have hbound : -(c / a) ≤ r ↔ 0 ≤ a * r + c := by
      rw [Int.neg_le_iff, Int.le_ediv_iff_mul_le ha, neg_mul, mul_comm r a]
      omega
    simp only [trimRowStep, ite_eq_left ha, mem_Icc, max_le_iff, hbound]
    rw [and_right_comm]
  · by_cases hb : a < 0
    · have hbound : r ≤ c / (-a) ↔ 0 ≤ a * r + c := by
        rw [Int.le_ediv_iff_mul_le (neg_pos.mpr hb), mul_neg, mul_comm r a]
        omega
      simp only [trimRowStep, ite_eq_right ha, ite_eq_left hb, mem_Icc, le_min_iff, hbound, and_assoc]
    · have hz : a = 0 := by omega
      subst a
      by_cases hc : c < 0
      · simp [trimRowStep, hc, not_le.mpr hc]
      · simp [trimRowStep, hc, le_of_not_gt hc]

/-- A row survives trimming exactly when it is in bounds and satisfies every test. -/
theorem mem_trimRows (lo hi r : ℤ) (tests : List (ℤ × ℤ)) :
    r ∈ Icc (trimRows lo hi tests).1 (trimRows lo hi tests).2 ↔
      r ∈ Icc lo hi ∧ ∀ z ∈ tests, 0 ≤ z.1 * r + z.2 := by
  induction tests generalizing lo hi with
  | nil => simp [trimRows]
  | cons z rest ih =>
    obtain ⟨a, c⟩ := z
    let bounds := trimRowStep lo hi a c
    simp only [trimRows, List.forall_mem_cons]
    by_cases hb : bounds.1 ≤ bounds.2
    · rw [ite_eq_left hb, ih, mem_trimRowStep, and_assoc]
    · have hemp : Icc bounds.1 bounds.2 = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hb)
      rw [ite_eq_right hb, ← and_assoc, ← mem_trimRowStep, hemp]
      simp

/-- Shift the clipped row interval to a natural range, including when it is empty. -/
theorem sum_trimRows (lo hi : ℤ) (tests : List (ℤ × ℤ)) (f : ℤ → ℤ) :
    let bounds := trimRows lo hi tests
    (∑ r ∈ Icc bounds.1 bounds.2, f r) =
      ∑ i ∈ range (bounds.2 - bounds.1 + 1).toNat, f (bounds.1 + i) := by
  intro bounds
  rw [Int.Icc_eq_finset_map, sum_map,
    show bounds.2 + 1 - bounds.1 = bounds.2 - bounds.1 + 1 by omega]
  rfl

/-!
# First-index tie breaking in the line sum

Choose the least index among the maximisers or minimisers. This is equivalent
to imposing strict comparison with earlier indices and weak comparison with
later indices. After clearing positive denominators, a strict numerator test
is a weak test shifted by one.
-/

/-- Exactly one index maximises the value and strictly beats every earlier index. -/
theorem first_extremum {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] [LinearOrder α]
    (value : ι → α) :
    ∃! i, (∀ j, value j ≤ value i) ∧ (∀ j, j < i → value j < value i) := by
  obtain ⟨k, -, hk⟩ := exists_max_image univ value univ_nonempty
  let maxima := univ.filter (fun i => value i = value k)
  have hnonempty : maxima.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let i := maxima.min' hnonempty
  have hi : value i = value k := (mem_filter.mp (min'_mem maxima hnonempty)).2
  have hmax (j : ι) : value j ≤ value i := by simpa only [hi] using hk j (mem_univ j)
  have hbefore (j : ι) (hj : j < i) : value j < value i := by
    apply lt_of_le_of_ne (hmax j)
    intro h
    have hjmem : j ∈ maxima := mem_filter.mpr ⟨mem_univ _, h.trans hi⟩
    exact (not_le_of_gt hj) (min'_le maxima j hjmem)
  refine ⟨i, ⟨hmax, hbefore⟩, ?_⟩
  rintro j ⟨hjMax, hjBefore⟩
  exact le_antisymm
    (le_of_not_gt fun h => (hjBefore i h).not_ge (hmax j))
    (le_of_not_gt fun h => (hbefore j h).not_ge (hjMax i))

/-- Exactly one index minimises the value and is strictly below every earlier index. -/
theorem first_minimum {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] [LinearOrder α]
    (value : ι → α) :
    ∃! i, (∀ j, value i ≤ value j) ∧ (∀ j, j < i → value i < value j) :=
  first_extremum (α := αᵒᵈ) value

/-- The shifted integer numerator implements the requested rational comparison. -/
theorem select_cross_compare (x y d e : ℤ) (hd : 0 < d) (he : 0 < e) (strict : Bool) :
    0 ≤ x * e - y * d - (if strict then 1 else 0) ↔
      if strict then (y : ℚ) / e < (x : ℚ) / d else (y : ℚ) / e ≤ (x : ℚ) / d := by
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast hd
  have heQ : 0 < (e : ℚ) := by exact_mod_cast he
  cases strict
  · change 0 ≤ x * e - y * d - 0 ↔ (y : ℚ) / e ≤ (x : ℚ) / d
    rw [sub_zero, sub_nonneg, div_le_div_iff₀ heQ hdQ, ← Int.cast_mul, ← Int.cast_mul, Int.cast_le]
  · change 0 ≤ x * e - y * d - 1 ↔ (y : ℚ) / e < (x : ℚ) / d
    rw [div_lt_div_iff₀ heQ hdQ, ← Int.cast_mul, ← Int.cast_mul, Int.cast_lt]
    omega

/-- Evaluate the sum on an ordered strip with the recursive floor moments. -/
theorem fast_strip_sum (n : ℕ) (start u v d w x e A B C : ℤ)
    (hd : 0 < d) (he : 0 < e)
    (h : ∀ i ∈ range n, (u * (start + i) + v) * e ≤ (w * (start + i) + x) * d) :
    (∑ i ∈ range n, ∑ s ∈ stripInterval (u * (start + i) + v) (w * (start + i) + x) d e,
      (A * (start + i) + B * s + C)) =
      stripPrefix A B C start (fastMoments n w (w * start + x) e) -
        stripPrefix A B C start (fastMoments n u (u * start + v - 1) d) := by
  rw [fastMoments_eq n w (w * start + x) e he,
    fastMoments_eq n u (u * start + v - 1) d hd]
  exact strip_sum n start u v d w x e A B C hd he h

private theorem stripInterval_empty_of_unordered {lower upper d e : ℤ}
    (hd : 0 < d) (he : 0 < e) (h : upper * d < lower * e) :
    stripInterval lower upper d e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hl, hu⟩ := (mem_stripInterval hd he).mp hs
  apply h.not_ge
  calc
    lower * e ≤ (s * d) * e := mul_le_mul_of_nonneg_right hl he.le
    _ = (s * e) * d := mul_right_comm s d e
    _ ≤ upper * d := mul_le_mul_of_nonneg_right hu hd.le

private theorem strip_order_test (u v d w x e r : ℤ) :
    0 ≤ (w * d - u * e) * r + (x * d - v * e) ↔
      (u * r + v) * e ≤ (w * r + x) * d := by
  rw [show (w * d - u * e) * r + (x * d - v * e) =
    (w * r + x) * d - (u * r + v) * e by ring, sub_nonneg]

/-- Clip all row tests and evaluate the resulting affine strip by two floor prefixes. -/
theorem clipped_strip_sum (lo hi u v d w x e A B C : ℤ) (hd : 0 < d) (he : 0 < e)
    (tests : List (ℤ × ℤ)) :
    let bounds := trimRows lo hi ((w * d - u * e, x * d - v * e) :: tests)
    let n := (bounds.2 - bounds.1 + 1).toNat
    (∑ r ∈ (Icc lo hi).filter (fun r => ∀ z ∈ tests, 0 ≤ z.1 * r + z.2),
      ∑ s ∈ stripInterval (u * r + v) (w * r + x) d e, (A * r + B * s + C)) =
      stripPrefix A B C bounds.1 (fastMoments n w (w * bounds.1 + x) e) -
        stripPrefix A B C bounds.1 (fastMoments n u (u * bounds.1 + v - 1) d) := by
  let tests' := (w * d - u * e, x * d - v * e) :: tests
  let bounds := trimRows lo hi tests'
  let n := (bounds.2 - bounds.1 + 1).toNat
  let rows := (Icc lo hi).filter (fun r => ∀ z ∈ tests, 0 ≤ z.1 * r + z.2)
  let f (r : ℤ) := ∑ s ∈ stripInterval (u * r + v) (w * r + x) d e, (A * r + B * s + C)
  have hclip (r : ℤ) : r ∈ Icc bounds.1 bounds.2 ↔
      r ∈ rows ∧ (u * r + v) * e ≤ (w * r + x) * d := by
    dsimp only [bounds, tests', rows]
    rw [mem_trimRows, List.forall_mem_cons, mem_filter, strip_order_test]
    tauto
  have hrows : (∑ r ∈ rows, f r) = ∑ r ∈ Icc bounds.1 bounds.2, f r := by
    symm
    apply sum_subset (fun r hr => ((hclip r).mp hr).1)
    intro r hr hnot
    have hbad : (w * r + x) * d < (u * r + v) * e :=
      lt_of_not_ge fun horder => hnot ((hclip r).mpr ⟨hr, horder⟩)
    simp [f, stripInterval_empty_of_unordered hd he hbad]
  have hordered (i : ℕ) (hi : i ∈ range n) :
      (u * (bounds.1 + i) + v) * e ≤ (w * (bounds.1 + i) + x) * d := by
    have hi' : i < (bounds.2 - bounds.1 + 1).toNat := mem_range.mp hi
    have hr : bounds.1 + (i : ℤ) ∈ Icc bounds.1 bounds.2 := by
      rw [mem_Icc]
      omega
    exact ((hclip _).mp hr).2
  calc
    _ = ∑ r ∈ Icc bounds.1 bounds.2, f r := hrows
    _ = ∑ i ∈ range n, f (bounds.1 + i) := sum_trimRows lo hi tests' f
    _ = _ := fast_strip_sum n bounds.1 u v d w x e A B C hd he hordered

end BinarySquares.Line

#print axioms BinarySquares.Line.fastMoments_eq
#print axioms BinarySquares.Line.mem_stripInterval
#print axioms BinarySquares.Line.strip_sum
#print axioms BinarySquares.Line.carry_inverse
#print axioms BinarySquares.Line.carry_pairs_dvd
#print axioms BinarySquares.Line.carry_pairs
#print axioms BinarySquares.Line.mem_trimRows
#print axioms BinarySquares.Line.sum_trimRows
#print axioms BinarySquares.Line.first_extremum
#print axioms BinarySquares.Line.first_minimum
#print axioms BinarySquares.Line.select_cross_compare
#print axioms BinarySquares.Line.fast_strip_sum
#print axioms BinarySquares.Line.clipped_strip_sum

/-!
# Polygon sums and rational line lengths for four binary squares

Research directed by Baris Ari at BarisLabs. Codex agents developed the proofs.
The motivating question follows Conjecture 14, MFCS 2018, p. 18:13.

The fast sum handles one polygon. The rational count estimate below still
sums directly over the carry lattice. It retains the exact noncomputable
correction for three or four longest blocks.

# Affine sums on a lattice polygon

On each row, choose the first greatest lower bound and the first least
upper bound. The selection tests become affine integer row tests after
clearing denominators. Clip the rows for each pair and subtract two
floor-moment prefixes.
-/

namespace BinarySquares.Line

open Finset

/-- The rational value of the bound at row `r`. -/
def PolygonBound.value (b : PolygonBound) (r : ℤ) : ℚ :=
  (b.num r : ℚ) / b.d

attribute [-instance] Int.instConditionallyCompleteLinearOrder in
/-- All allowable rows between the inclusive endpoints. -/
def polygonRows (lo hi : ℤ) (tests : List (ℤ × ℤ)) : Finset ℤ :=
  (Icc lo hi).filter fun r => ∀ z ∈ tests, 0 ≤ z.1 * r + z.2

/-- The allowed rows are exactly the ones satisfying the endpoint and row tests. -/
theorem mem_polygonRows {lo hi r : ℤ} {tests : List (ℤ × ℤ)} :
    r ∈ polygonRows lo hi tests ↔
      r ∈ Icc lo hi ∧ ∀ z ∈ tests, 0 ≤ z.1 * r + z.2 :=
  mem_filter

/-- Start with the first pair's strip, then require all vertical inequalities. -/
def polygonColumns {l u : ℕ} (lower : Fin (l + 1) → PolygonBound)
    (upper : Fin (u + 1) → PolygonBound) (r : ℤ) : Finset ℤ :=
  (stripInterval ((lower 0).num r) ((upper 0).num r) (lower 0).d (upper 0).d).filter
    fun s => (∀ i, (lower i).num r ≤ s * (lower i).d) ∧
      (∀ j, s * (upper j).d ≤ (upper j).num r)

/-- Vertical membership is equivalent to all cross-multiplied inequalities. -/
theorem mem_polygonColumns {l u : ℕ} {lower : Fin (l + 1) → PolygonBound}
    {upper : Fin (u + 1) → PolygonBound} {r s : ℤ} :
    s ∈ polygonColumns lower upper r ↔
      (∀ i, (lower i).num r ≤ s * (lower i).d) ∧ (∀ j, s * (upper j).d ≤ (upper j).num r) := by
  rw [polygonColumns, mem_filter, mem_stripInterval (lower 0).d_pos (upper 0).d_pos]
  exact ⟨And.right, fun h => ⟨⟨h.1 0, h.2 0⟩, h⟩⟩

private theorem polygon_bound_le_int (b : PolygonBound) (r s : ℤ) :
    b.value r ≤ (s : ℚ) ↔ b.num r ≤ s * b.d := by
  have hd : (0 : ℚ) < b.d := by exact_mod_cast b.d_pos
  rw [PolygonBound.value, div_le_iff₀ hd, ← Int.cast_mul, Int.cast_le]

private theorem polygon_int_le_bound (b : PolygonBound) (r s : ℤ) :
    (s : ℚ) ≤ b.value r ↔ s * b.d ≤ b.num r := by
  have hd : (0 : ℚ) < b.d := by exact_mod_cast b.d_pos
  rw [PolygonBound.value, le_div_iff₀ hd, ← Int.cast_mul, Int.cast_le]

/-- Vertical membership is equivalent to all rational lower and upper bounds. -/
theorem mem_polygonColumns_value {l u : ℕ} {lower : Fin (l + 1) → PolygonBound}
    {upper : Fin (u + 1) → PolygonBound} {r s : ℤ} :
    s ∈ polygonColumns lower upper r ↔
      (∀ i, (lower i).value r ≤ (s : ℚ)) ∧ (∀ j, (s : ℚ) ≤ (upper j).value r) := by
  simp only [mem_polygonColumns, polygon_bound_le_int, polygon_int_le_bound]

private theorem polygon_columns_selected {l u : ℕ} (lower : Fin (l + 1) → PolygonBound)
    (upper : Fin (u + 1) → PolygonBound) (r : ℤ) (i : Fin (l + 1)) (j : Fin (u + 1))
    (hl : ∀ k, (lower k).value r ≤ (lower i).value r)
    (hu : ∀ k, (upper j).value r ≤ (upper k).value r) :
    polygonColumns lower upper r =
      stripInterval ((lower i).num r) ((upper j).num r) (lower i).d (upper j).d := by
  ext s
  rw [mem_polygonColumns_value, mem_stripInterval (lower i).d_pos (upper j).d_pos,
    ← polygon_bound_le_int, ← polygon_int_le_bound]
  exact ⟨fun h => ⟨h.1 i, h.2 j⟩,
    fun h => ⟨fun k => (hl k).trans h.1, fun k => h.2.trans (hu k)⟩⟩

/-- The row test selects rows with the prescribed ordering of two bounds. -/
theorem polygon_compare_test (x y : PolygonBound) (r : ℤ) (strict : Bool) :
    0 ≤ (polygonCompareTest x y strict).1 * r + (polygonCompareTest x y strict).2 ↔
      if strict then y.value r < x.value r else y.value r ≤ x.value r := by
  rw [show (polygonCompareTest x y strict).1 * r + (polygonCompareTest x y strict).2 =
    x.num r * y.d - y.num r * x.d - (if strict then 1 else 0) by
      simp only [polygonCompareTest, PolygonBound.num]
      ring]
  exact select_cross_compare _ _ _ _ x.d_pos y.d_pos strict

private theorem polygon_first_iff {n : ℕ} (x y : Fin (n + 1) → ℚ) (i : Fin (n + 1))
    (hself : y i = x i) :
    (∀ j, j ≠ i → if j < i then y j < x j else y j ≤ x j) ↔
      (∀ j, y j ≤ x j) ∧ (∀ j, j < i → y j < x j) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j hj => by simpa only [ite_eq_left hj] using h j hj.ne⟩
    by_cases he : j = i
    · simp [he, hself]
    · have hj := h j he
      split at hj
      · exact hj.le
      · exact hj
  · intro h j _
    split
    · exact h.2 j ‹j < i›
    · exact h.1 j

/-- Passing the selection tests is equivalent to winning all comparisons, with index ties. -/
theorem polygon_select_tests {n : ℕ} (bounds : Fin (n + 1) → PolygonBound)
    (i : Fin (n + 1)) (r : ℤ) (largest : Bool) :
    (∀ z ∈ polygonSelect bounds i largest, 0 ≤ z.1 * r + z.2) ↔
      if largest then
        (∀ j, (bounds j).value r ≤ (bounds i).value r) ∧
          (∀ j, j < i → (bounds j).value r < (bounds i).value r)
      else
        (∀ j, (bounds i).value r ≤ (bounds j).value r) ∧
          (∀ j, j < i → (bounds i).value r < (bounds j).value r) := by
  cases largest <;>
    simp only [polygonSelect, Bool.false_eq_true, ite_false, ite_true, List.forall_mem_map,
      List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, polygon_compare_test,
      decide_eq_true_eq] <;>
    exact polygon_first_iff _ _ i rfl

/-- The fast bound-pair sum equals direct lattice enumeration, including empty ranges. -/
theorem polygon_sum {l u : ℕ} (lo hi : ℤ) (lower : Fin (l + 1) → PolygonBound)
    (upper : Fin (u + 1) → PolygonBound) (tests : List (ℤ × ℤ)) (A B C : ℤ) :
    (∑ r ∈ polygonRows lo hi tests, ∑ s ∈ polygonColumns lower upper r, (A * r + B * s + C)) =
      fastPolygonSum lo hi lower upper tests A B C := by
  classical
  let piece (p : Fin (l + 1) × Fin (u + 1)) :=
    polygonSelect lower p.1 true ++ polygonSelect upper p.2 false
  let rowSum (p : Fin (l + 1) × Fin (u + 1)) (r : ℤ) :=
    ∑ s ∈ stripInterval ((lower p.1).num r) ((upper p.2).num r) (lower p.1).d (upper p.2).d,
      (A * r + B * s + C)
  calc
    _ = ∑ p, ∑ r ∈ polygonRows lo hi (tests ++ piece p), rowSum p r := by
      -- Every surviving row contributes to exactly one pair of indices.
      simp only [polygonRows, sum_filter, List.forall_mem_append]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      by_cases ht : ∀ z ∈ tests, 0 ≤ z.1 * r + z.2
      · obtain ⟨i, hiMax, hiUnique⟩ := first_extremum (fun i => (lower i).value r)
        obtain ⟨j, hjMin, hjUnique⟩ := first_minimum (fun j => (upper j).value r)
        let p := (i, j)
        have hp (q : Fin (l + 1) × Fin (u + 1)) :
            (∀ z ∈ piece q, 0 ≤ z.1 * r + z.2) ↔ q = p := by
          simp only [piece, List.forall_mem_append, polygon_select_tests, ite_true,
            Bool.false_eq_true, ite_false]
          exact ⟨fun h => Prod.ext (hiUnique _ h.1) (hjUnique _ h.2),
            by rintro rfl; exact ⟨hiMax, hjMin⟩⟩
        simp only [ite_eq_left ht, and_iff_right ht, hp, sum_ite_eq', mem_univ, ite_true]
        exact congrArg (fun cols => ∑ s ∈ cols, (A * r + B * s + C))
          (polygon_columns_selected lower upper r i j hiMax.1 hjMin.1)
      · simp only [ht, false_and, ite_false, sum_const_zero]
    _ = _ := by
      -- A row with reversed real endpoints has an empty integer slice.
      apply sum_congr rfl
      intro p _
      simpa only [rowSum, polygonRows, polygonStrip, polygonCompareTest, Bool.false_eq_true,
        ite_false, sub_zero, PolygonBound.num, List.append_assoc] using
        clipped_strip_sum lo hi (lower p.1).a (lower p.1).c (lower p.1).d
          (upper p.2).a (upper p.2).c (upper p.2).d A B C (lower p.1).d_pos
          (upper p.2).d_pos (tests ++ piece p)

/-- A common weight denominator is applied once after summing the integer numerators. -/
theorem polygon_sum_rat {l u : ℕ} (lo hi : ℤ) (lower : Fin (l + 1) → PolygonBound)
    (upper : Fin (u + 1) → PolygonBound) (tests : List (ℤ × ℤ)) (A B C den : ℤ) :
    (∑ r ∈ polygonRows lo hi tests, ∑ s ∈ polygonColumns lower upper r,
      ((A * r + B * s + C : ℤ) : ℚ) / (den : ℚ)) =
        (fastPolygonSum lo hi lower upper tests A B C : ℚ) / (den : ℚ) := by
  simp_rw [div_eq_mul_inv, ← sum_mul, ← Int.cast_sum]
  rw [polygon_sum]

/-!
# Exact rational length of a carry slice

Eliminate the first and third coordinates using the carry equations.
Each positive slope clips the middle interval at two rational endpoints.
Test constant coordinates directly and use open and closed intervals to
identify the real supremum and infimum for every positive-length slice.
The half-widths agree with integer halving in the calculator because
the pattern widths there are even.
-/

section

attribute [-instance] Int.instConditionallyCompleteLinearOrder

/-- Lower endpoint for the width constraint on `(F - k * u) / a`. -/
def lineLowerEndpoint (F k a W : ℤ) : ℚ := ((F - a * W : ℤ) : ℚ) / k

/-- Upper endpoint, with both numerator and denominator doubled. -/
def lineUpperEndpoint (F k a W : ℤ) : ℚ := ((2 * F - a * W : ℤ) : ℚ) / ↑(2 * k)

/-- A constant coordinate must meet its half-open width bounds. -/
@[expose] def lineSlopeOK (F k a W : ℤ) : Prop := k ≠ 0 ∨ (a * W ≤ 2 * F ∧ F < a * W)

instance (F k a W : ℤ) : Decidable (lineSlopeOK F k a W) := by
  unfold lineSlopeOK
  infer_instance

/-- Keep the range for a constant coordinate, or clip it at both endpoints. -/
def lineClipRat (R : ℚ × ℚ) (F k a W : ℤ) : ℚ × ℚ :=
  if k = 0 then R else
    (max R.1 (lineLowerEndpoint F k a W), min R.2 (lineUpperEndpoint F k a W))

/-- Lower and upper endpoints after clipping the middle coordinate's range twice. -/
def lineEndpointsRat (D I J a b n t : ℤ) : ℚ × ℚ :=
  let S := n - J * t
  let f := t - S
  lineClipRat (lineClipRat ((I : ℚ) / 2, I) f b a D) (a * S - f) (a - b) a J

/-- Width of the clipped interval when both constant tests pass. -/
def lineLengthRat (D I J a b n t : ℤ) : ℚ :=
  let S := n - J * t
  let f := t - S
  let R := lineEndpointsRat D I J a b n t
  if lineSlopeOK f b a D ∧ lineSlopeOK (a * S - f) (a - b) a J then
    max 0 (R.2 - R.1)
  else 0

/-- Exact rational interval length times the density of the integral congruence class. -/
def lineWeightRat (D I J a b n t : ℤ) : ℚ :=
  if (Int.gcd a b : ℤ) ∣ t - (n - J * t) then
    (Int.gcd a b : ℚ) / (a : ℚ) * lineLengthRat D I J a b n t
  else 0

end

/-- The width condition on the coordinate eliminated from a carry equation. -/
private def lineWidthOK (F k a W : ℤ) (u : ℝ) : Prop :=
  let x := ((F : ℝ) - (k : ℝ) * u) / (a : ℝ)
  (W : ℝ) ≤ 2 * x ∧ x < W

/-- A feasible middle coordinate determines both other coordinates uniquely. -/
private theorem lineFeasible_coordinates (D I J a b n t : ℤ) (u : ℝ) (ha : 0 < a) :
    u ∈ feasible D I J a b n t ↔
      let S := n - J * t
      let f := t - S
      (I : ℝ) ≤ 2 * u ∧ u < I ∧
        lineWidthOK f b a D u ∧ lineWidthOK (a * S - f) (a - b) a J u := by
  let S := n - J * t
  let f := t - S
  let x := ((f : ℝ) - (b : ℝ) * u) / (a : ℝ)
  let z := ((↑(a * S - f) : ℝ) - (↑(a - b) : ℝ) * u) / (a : ℝ)
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs : x + u + z = (S : ℝ) := by
    dsimp [x, z]
    push_cast
    field_simp
    ring
  have hf : (a : ℝ) * x + (b : ℝ) * u = (f : ℝ) := by
    dsimp [x]
    rw [mul_div_cancel₀ _ haR, sub_add_cancel]
  constructor
  · rintro ⟨x', z', hxL, hxU, huL, huU, hzL, hzU, hs', hf'⟩
    have hx : x' = x := mul_left_cancel₀ haR (by linarith only [hf, hf'])
    have hz : z' = z := by linarith only [hx, hs, hs']
    subst x' z'
    exact ⟨huL, huU, ⟨hxL, hxU⟩, hzL, hzU⟩
  · rintro ⟨huL, huU, ⟨hxL, hxU⟩, hzL, hzU⟩
    exact ⟨x, z, hxL, hxU, huL, huU, hzL, hzU, hs, hf⟩

/-- A zero slope leaves a strict test at the upper width bound. -/
private theorem lineWidth_zero {F a W : ℤ} {u : ℝ} (ha : 0 < a) :
    lineWidthOK F 0 a W u ↔ lineSlopeOK F 0 a W := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  simp only [lineWidthOK, lineSlopeOK, Int.cast_zero, zero_mul, sub_zero, ne_eq,
    not_true_eq_false, false_or]
  rw [← mul_div_assoc, le_div_iff₀ haR, div_lt_iff₀ haR]
  norm_cast
  rw [mul_comm W a]

/-- With positive slope the width condition is open below and closed above. -/
private theorem lineWidth_pos {F k a W : ℤ} {u : ℝ} (ha : 0 < a) (hk : 0 < k) :
    lineWidthOK F k a W u ↔
      (↑(lineLowerEndpoint F k a W) : ℝ) < u ∧ u ≤ (lineUpperEndpoint F k a W : ℚ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold lineWidthOK lineLowerEndpoint lineUpperEndpoint
  push_cast
  rw [← mul_div_assoc, le_div_iff₀ haR, div_lt_iff₀ haR, div_lt_iff₀ hkR,
    le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
  rw [and_comm]
  apply and_congr <;> constructor <;> intro h <;> linarith only [h]

/-- Any realised width satisfies the constant test. -/
private theorem lineSlopeOK_of_width {F k a W : ℤ} {u : ℝ} (ha : 0 < a)
    (hu : lineWidthOK F k a W u) : lineSlopeOK F k a W := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact (lineWidth_zero ha).mp hu
  · exact Or.inl hk

/-- Clipping contains the new open interval and bounds all remaining points by its closure. -/
private theorem lineClip_bounds (R : ℚ × ℚ) (F k a W : ℤ) (ha : 0 < a) (hk : 0 ≤ k)
    (hOK : lineSlopeOK F k a W) :
    let T := lineClipRat R F k a W
    Set.Ioo (T.1 : ℝ) (T.2 : ℝ) ⊆ {u | u ∈ Set.Ioo (R.1 : ℝ) (R.2 : ℝ) ∧
      lineWidthOK F k a W u} ∧
    {u | u ∈ Set.Icc (R.1 : ℝ) (R.2 : ℝ) ∧ lineWidthOK F k a W u} ⊆
      Set.Icc (T.1 : ℝ) (T.2 : ℝ) := by
  by_cases hk0 : k = 0
  · subst k
    simp only [lineClipRat]
    exact ⟨fun _ hu => ⟨hu, (lineWidth_zero ha).mpr hOK⟩, fun _ hu => hu.1⟩
  · have hk' := lt_of_le_of_ne hk (Ne.symm hk0)
    simp only [lineClipRat, ite_eq_right hk0, Rat.cast_max, Rat.cast_min]
    constructor
    · intro u hu
      obtain ⟨hl, hxl⟩ := max_lt_iff.mp hu.1
      obtain ⟨hu, hxu⟩ := lt_min_iff.mp hu.2
      exact ⟨⟨hl, hu⟩, (lineWidth_pos ha hk').mpr ⟨hxl, hxu.le⟩⟩
    · intro u hu
      obtain ⟨⟨hl, hu⟩, hx⟩ := hu
      obtain ⟨hxl, hxu⟩ := (lineWidth_pos ha hk').mp hx
      exact ⟨max_le hl hxl.le, le_min hu hxu⟩

/-- When both constant tests hold, open and closed intervals sandwich the slice. -/
private theorem lineFeasible_bounds (D I J a b n t : ℤ) (ha : 0 < a) (hb : 0 ≤ b)
    (hba : b ≤ a)
    (hOK : let S := n - J * t; let f := t - S
      lineSlopeOK f b a D ∧ lineSlopeOK (a * S - f) (a - b) a J) :
    let R := lineEndpointsRat D I J a b n t
    Set.Ioo (R.1 : ℝ) (R.2 : ℝ) ⊆ feasible D I J a b n t ∧
      feasible D I J a b n t ⊆ Set.Icc (R.1 : ℝ) (R.2 : ℝ) := by
  let S := n - J * t
  let f := t - S
  let M : ℚ × ℚ := ((I : ℚ) / 2, I)
  let C := lineClipRat M f b a D
  let R := lineClipRat C (a * S - f) (a - b) a J
  obtain ⟨hxI, hxO⟩ := lineClip_bounds M f b a D ha hb hOK.1
  obtain ⟨hzI, hzO⟩ := lineClip_bounds C (a * S - f) (a - b) a J ha (sub_nonneg.mpr hba) hOK.2
  have hM : (M.1 : ℝ) = (I : ℝ) / 2 := by simp [M]
  change Set.Ioo (R.1 : ℝ) (R.2 : ℝ) ⊆ _ ∧ _ ⊆ Set.Icc (R.1 : ℝ) (R.2 : ℝ)
  constructor
  · intro u hu
    obtain ⟨hm, hz⟩ := hzI hu
    obtain ⟨⟨hl, hu⟩, hx⟩ := hxI hm
    rw [hM] at hl
    exact (lineFeasible_coordinates D I J a b n t u ha).mpr ⟨by linarith, hu, hx, hz⟩
  · intro u hu
    obtain ⟨hl, hu, hx, hz⟩ := (lineFeasible_coordinates D I J a b n t u ha).mp hu
    have hl' : (M.1 : ℝ) ≤ u := by rw [hM]; linarith
    exact hzO ⟨hxO ⟨⟨hl', hu.le⟩, hx⟩, hz⟩

/-- A nonempty set between an open and closed interval has their length. -/
private theorem lineLength_sandwich {s : Set ℝ} {L U : ℝ} (hs : s.Nonempty)
    (hi : Set.Ioo L U ⊆ s) (ho : s ⊆ Set.Icc L U) :
    max 0 (sSup s - sInf s) = max 0 (U - L) := by
  have hinf : L ≤ sInf s := le_csInf hs fun _ hu => (ho hu).1
  have hsup : sSup s ≤ U := csSup_le hs fun _ hu => (ho hu).2
  by_cases h : L < U
  · have hne := Set.nonempty_Ioo.mpr h
    have hl := csInf_le_csInf ⟨L, fun _ hu => (ho hu).1⟩ hne hi
    have hu := csSup_le_csSup ⟨U, fun _ hu => (ho hu).2⟩ hne hi
    rw [csInf_Ioo h] at hl
    rw [csSup_Ioo h] at hu
    rw [le_antisymm hl hinf, le_antisymm hsup hu]
  · have hUL := le_of_not_gt h
    rw [max_eq_left (sub_nonpos.mpr (hsup.trans (hUL.trans hinf))),
      max_eq_left (sub_nonpos.mpr hUL)]

/-- The real carry term equals a computable rational for every signed carry and residual. -/
theorem lineTerm_rational (D I J a b n t : ℤ) (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    lineTerm D I J a b n t = (lineWeightRat D I J a b n t : ℝ) := by
  classical
  let S := n - J * t
  let f := t - S
  let s := feasible D I J a b n t
  let R := lineEndpointsRat D I J a b n t
  let g := Int.gcd a b
  unfold lineTerm lineWeightRat
  by_cases hd : (Int.gcd a b : ℤ) ∣ t - (n - J * t)
  · simp only [hd, true_and, ite_true]
    change (if s.Nonempty then (g : ℝ) / a * max 0 (sSup s - sInf s) else 0) =
      (↑((g : ℚ) / a * lineLengthRat D I J a b n t) : ℝ)
    unfold lineLengthRat
    by_cases hOK : lineSlopeOK f b a D ∧ lineSlopeOK (a * S - f) (a - b) a J
    · rw [ite_eq_left hOK]
      push_cast
      obtain ⟨hi, ho⟩ := lineFeasible_bounds D I J a b n t ha hb hba hOK
      by_cases hs : s.Nonempty
      · rw [ite_eq_left hs, lineLength_sandwich hs hi ho]
      · have h : (R.2 : ℝ) ≤ R.1 := le_of_not_gt fun hlt =>
          hs ((Set.nonempty_Ioo.mpr hlt).mono hi)
        rw [ite_eq_right hs, max_eq_left (sub_nonpos.mpr h), mul_zero]
    · have hs : ¬ s.Nonempty := by
        rintro ⟨u, hu⟩
        obtain ⟨_, _, hx, hz⟩ := (lineFeasible_coordinates D I J a b n t u ha).mp hu
        exact hOK ⟨lineSlopeOK_of_width ha hx, lineSlopeOK_of_width ha hz⟩
      rw [ite_eq_right hOK, ite_eq_right hs, mul_zero, Rat.cast_zero]
  · simp only [hd, false_and, ite_false, Rat.cast_zero]

/-!
# Reindex the carry sum onto two progressions

A nonzero summand supplies both the carry congruence and a strictly positive sum
of the three real coefficients. With a nonnegative fourth coefficient, positivity
places the carry in both cutoffs. The affine substitution is therefore a bijection
on the nonzero terms of the two finite sums.
-/

/-- Every nonzero term passes the congruence and has a feasible middle coordinate. -/
private theorem lineTerm_support {D I J a b n t : ℤ} (h : lineTerm D I J a b n t ≠ 0) :
    (Int.gcd a b : ℤ) ∣ t - (n - J * t) ∧ (feasible D I J a b n t).Nonempty := by
  by_contra hn
  exact h (by simp [lineTerm, hn])

private theorem mem_carry_range {lo hi shift step x : ℤ} (hstep : 0 < step) :
    x ∈ Icc (-((shift - lo) / step)) ((hi - shift) / step) ↔
      shift + step * x ∈ Icc lo hi := by
  rw [mem_Icc, mem_Icc, Int.neg_le_iff, Int.le_ediv_iff_mul_le hstep,
    Int.le_ediv_iff_mul_le hstep, neg_mul, mul_comm x step]
  omega

private theorem carry_range_support {D I J a b n t : ℤ}
    (hD : 0 < D) (hI : 0 < I) (hJ : 1 ≤ J) (hnz : lineTerm D I J a b n t ≠ 0) :
    (Int.gcd a b : ℤ) ∣ t - (n - J * t) ∧ J * t < n := by
  obtain ⟨hdvd, u, x, z, hx, _, hu, _, hz, _, hsum, _⟩ := lineTerm_support hnz
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hI' : (0 : ℝ) < I := by exact_mod_cast hI
  have hJ' : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hpos : (0 : ℝ) < (↑(n - J * t) : ℝ) := by
    linarith only [hx, hu, hz, hsum, hD', hI', hJ']
  have hn : 0 < n - J * t := by exact_mod_cast hpos
  exact ⟨hdvd, sub_pos.mp hn⟩

/-- The two clipped carry progressions give exactly the original finite line sum. -/
theorem carry_reindex (D I J B a b N : ℤ) (hD : 0 < D) (hI : 0 < I) (hJ : 1 ≤ J)
    (hB : 0 < B) (ha : 0 < a) :
    let A := B + 1
    let C := J + 1
    let g : ℤ := Int.gcd a b
    let d : ℤ := Int.gcd C g
    let e : ℤ := Int.gcd A d
    let q := d / e
    let m := g / d
    let w0 := ((N / e) * carryInv (A / e) q) % q
    let inv := carryInv (C / d) m
    let t0 := (inv * ((N - A * w0) / d)) % m
    let p := (-inv * (A / e)) % m
    let left := -((w0 - B / 2) / q)
    let right := (B - 1 - w0) / q
    (∑ w ∈ Ico (B / 2) B, ∑ t ∈ Icc 0 (N - A * w), lineTerm D I J a b (N - A * w) t) =
      if e ∣ N then
        ∑ r ∈ Icc left right, ∑ s ∈ Icc (-((t0 + p * r) / m)) ((N / J - (t0 + p * r)) / m),
          lineTerm D I J a b (N - A * (w0 + q * r)) (t0 + p * r + m * s)
      else 0 := by
  intro A C g d e q m w0 inv t0 p left right
  let n (w : ℤ) := N - A * w
  let f (w t : ℤ) := lineTerm D I J a b (n w) t
  let W (r : ℤ) := w0 + q * r
  let T (r : ℤ) := t0 + p * r
  have hsupport (w t : ℤ) (hnz : f w t ≠ 0) :
      (g ∣ N - A * w - C * t) ∧ J * t < n w := by
    obtain ⟨hdvd, hbound⟩ := carry_range_support hD hI hJ hnz
    have hneg : N - A * w - C * t = -(t - (n w - J * t)) := by dsimp [C, n]; ring
    exact ⟨hneg ▸ hdvd.neg_right, hbound⟩
  by_cases hN : e ∣ N
  · rw [ite_eq_left hN]
    have hg : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left b ha.ne')
    have hd : 0 < d := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right C hg.ne')
    have he : 0 < e := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right A hd.ne')
    have hq : 0 < q := Int.ediv_pos_of_pos_of_dvd hd he.le (Int.gcd_dvd_right A d)
    have hm : 0 < m := Int.ediv_pos_of_pos_of_dvd hg hd.le (Int.gcd_dvd_right C g)
    have hrows (r : ℤ) : r ∈ Icc left right ↔ W r ∈ Ico (B / 2) B := by
      rw [mem_carry_range hq, mem_Icc, mem_Ico]
      change (B / 2 ≤ W r ∧ W r ≤ B - 1) ↔ (B / 2 ≤ W r ∧ W r < B)
      omega
    have hcols (r s : ℤ) :
        s ∈ Icc (-(T r / m)) ((N / J - T r) / m) ↔ T r + m * s ∈ Icc 0 (N / J) := by
      simpa only [sub_zero] using
        (mem_carry_range (lo := 0) (hi := N / J) (shift := T r) (x := s) hm)
    have hbounds (w t : ℤ) (hw : w ∈ Ico (B / 2) B) (ht : 0 ≤ t) (hnz : f w t ≠ 0) :
        t ≤ n w ∧ t ≤ N / J := by
      have hw₀ : 0 ≤ w := (Int.ediv_nonneg hB.le (by decide)).trans (mem_Ico.mp hw).1
      have hnN : n w ≤ N := sub_le_self _ (mul_nonneg (by dsimp [A]; omega) hw₀)
      have htJ : t ≤ J * t := by simpa using mul_le_mul_of_nonneg_right hJ ht
      have htn := (hsupport w t hnz).2.le
      exact ⟨htJ.trans htn,
        (Int.le_ediv_iff_mul_le (show 0 < J by omega)).mpr
          (by simpa only [mul_comm t J] using htn.trans hnN)⟩
    -- Match the two nonzero supports. Their bounding rectangles may differ.
    simp only [sum_sigma']
    symm
    refine sum_bij_ne_zero (fun rs _ _ => ⟨W rs.1, T rs.1 + m * rs.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨r, s⟩ hrs hnz
      obtain ⟨hr, hs⟩ := mem_sigma.mp hrs
      have hw := (hrows r).mp hr
      have ht := (mem_Icc.mp ((hcols r s).mp hs)).1
      exact mem_sigma.mpr ⟨hw, mem_Icc.mpr ⟨ht, (hbounds _ _ hw ht hnz).1⟩⟩
    · intro ⟨r, s⟩ _ _ ⟨r', s'⟩ _ _ h
      have hw : W r = W r' := congrArg (fun rs : Σ _ : ℤ, ℤ => rs.1) h
      have hr : r = r' := mul_left_cancel₀ hq.ne' (add_left_cancel hw)
      subst r'
      have ht : T r + m * s = T r + m * s' := congrArg (fun rs : Σ _ : ℤ, ℤ => rs.2) h
      rw [mul_left_cancel₀ hm.ne' (add_left_cancel ht)]
    · intro ⟨w, t⟩ hwt hnz
      obtain ⟨hw, ht⟩ := mem_sigma.mp hwt
      obtain ⟨⟨r, s⟩, ⟨hw', ht'⟩, _⟩ :=
        (carry_pairs (w := w) (t := t) hg hN).mp (hsupport w t hnz).1
      have ht₀ := (mem_Icc.mp ht).1
      have htN : t ∈ Icc 0 (N / J) := mem_Icc.mpr ⟨ht₀, (hbounds w t hw ht₀ hnz).2⟩
      subst w t
      exact ⟨⟨r, s⟩, mem_sigma.mpr ⟨(hrows r).mpr hw, (hcols r s).mpr htN⟩, hnz, rfl⟩
    · exact fun _ _ _ => rfl
  · rw [ite_eq_right hN]
    refine sum_eq_zero fun w _ => sum_eq_zero fun t _ => ?_
    by_contra hnz
    exact hN (carry_pairs_dvd (hsupport w t hnz).1)

/-!
# Exact rejection bounds for the pattern calculator

A nonzero summand supplies a feasible real carry slice. Recombine the two
carry equations and apply the half-open bounds on each coefficient.
The calculator takes integer halves of even widths, so its lower endpoint
is exactly half the upper endpoint.
-/

/-- Each coefficient supplies both ends of its weighted contribution. -/
private theorem pattern_weight_bounds {W x : ℝ} (hW : 0 < W + 1) (hl : W ≤ 2 * x)
    (hu : x < W) : W * (W + 1) ≤ 2 * ((W + 1) * x) ∧ (W + 1) * x < W * (W + 1) := by
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left hl hW.le], ?_⟩
  rw [mul_comm W (W + 1)]
  exact mul_lt_mul_of_pos_left hu hW

/-- A nonzero pattern estimate lies in the calculator's exact half-open target range. -/
theorem pattern_support (N : ℤ) (m i j l : ℕ) (hl : 1 ≤ l) (_hlj : l ≤ j)
    (hji : j ≤ i) (_him : i ≤ m) (hjm : j < m) (hne : patternTerm N m i j l ≠ 0) :
    let D : ℤ := 2 ^ m
    let I : ℤ := 2 ^ i
    let J : ℤ := 2 ^ j
    let B : ℤ := 2 ^ l
    let T := D * (D + 1) + I * (I + 1) + J * (J + 1) + B * (B + 1)
    T ≤ 2 * N ∧ N < T := by
  unfold patternTerm at hne
  obtain ⟨w, hw, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  unfold lineSum at hsum
  obtain ⟨t, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨_, u, x, z, hx, hx', hu, hu', hz, hz', hs, ht⟩ := lineTerm_support hterm
  push_cast at hx hx' hu hu' hz hz' hs ht
  have hscale (k : ℕ) (hk : j ≤ k) :
      (2 : ℝ) ^ k = (2 ^ (k - j) - 1 + 1) * 2 ^ j := by
    rw [sub_add_cancel, ← pow_add, Nat.sub_add_cancel hk]
  have htotal : ((2 : ℝ) ^ m + 1) * x + (2 ^ i + 1) * u + (2 ^ j + 1) * z +
      (2 ^ l + 1) * w = N := by
    rw [hscale m hjm.le, hscale i hji]
    linear_combination ((2 : ℝ) ^ j + 1) * hs + (2 : ℝ) ^ j * ht
  have ⟨hwlo, hwhi⟩ := Finset.mem_Ico.mp hw
  have hwlo' : (2 : ℤ) ^ l ≤ 2 * w := by
    calc
      (2 : ℤ) ^ l = 2 * 2 ^ (l - 1) := by rw [← pow_succ', Nat.sub_add_cancel hl]
      _ ≤ 2 * w := by gcongr
  have hwl : (2 : ℝ) ^ l ≤ 2 * w := by exact_mod_cast hwlo'
  have hwu : (w : ℝ) < 2 ^ l := by exact_mod_cast hwhi
  have ⟨hxl, hxu⟩ := pattern_weight_bounds (by positivity) hx hx'
  have ⟨hul, huu⟩ := pattern_weight_bounds (by positivity) hu hu'
  have ⟨hzl, hzu⟩ := pattern_weight_bounds (by positivity) hz hz'
  have ⟨hwl', hwu'⟩ := pattern_weight_bounds (by positivity) hwl hwu
  let T : ℝ := 2 ^ m * (2 ^ m + 1) + 2 ^ i * (2 ^ i + 1) + 2 ^ j * (2 ^ j + 1) +
    2 ^ l * (2 ^ l + 1)
  have hlo : T ≤ 2 * (N : ℝ) := by linarith only [hxl, hul, hzl, hwl', htotal]
  have hhi : (N : ℝ) < T := by linarith only [hxu, huu, hzu, hwu', htotal]
  dsimp only [T] at hlo hhi
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-!
# Converting affine tests into vertical bounds

This is the normalisation used in the integer lattice sum for A290335/A298731.
Positive vertical coefficients give lower bounds, negative coefficients give
upper bounds, and zero coefficients give row tests.
-/

/-- Splitting the constraints preserves their conjunction at every lattice point. -/
private theorem region_split_iff (tests : List (ℤ × ℤ × ℤ)) (r s : ℤ) :
    (∀ z ∈ tests, 0 ≤ z.1 * r + z.2.1 * s + z.2.2) ↔
      let cuts := regionSplit tests
      (∀ z ∈ cuts.rows, 0 ≤ z.1 * r + z.2) ∧
        (∀ x ∈ cuts.lower, x.num r ≤ s * x.d) ∧ (∀ x ∈ cuts.upper, s * x.d ≤ x.num r) := by
  induction tests with
  | nil => simp [regionSplit]
  | cons z rest ih =>
    obtain ⟨a, b, c⟩ := z
    rw [List.forall_mem_cons, ih]
    rcases lt_trichotomy 0 b with hp | rfl | hn
    · have he : 0 ≤ a * r + b * s + c ↔ -a * r + -c ≤ s * b := by
        rw [neg_mul, mul_comm s b]
        omega
      simp only [regionSplit, dite_eq_left hp, List.forall_mem_cons, PolygonBound.num, he]
      tauto
    · simp only [regionSplit, lt_irrefl, dite_false, List.forall_mem_cons, zero_mul, add_zero]
      tauto
    · have he : 0 ≤ a * r + b * s + c ↔ s * (-b) ≤ a * r + c := by
        rw [mul_neg, mul_comm s b]
        omega
      simp only [regionSplit, dite_eq_right hn.not_gt, dite_eq_left hn, List.forall_mem_cons,
        PolygonBound.num, he]
      tauto

private theorem region_family_forall (head : PolygonBound) (tail : List PolygonBound)
    (p : PolygonBound → Prop) :
    (∀ i, p (regionFamily head tail i)) ↔ p head ∧ ∀ b ∈ tail, p b := by
  rw [← List.forall_mem_cons, List.forall_mem_iff_get]
  rfl

/-- Normalising affine tests and summing over bound pairs equals direct enumeration. -/
theorem region_sum (lo hi : ℤ) (lower upper : PolygonBound) (tests : List (ℤ × ℤ × ℤ))
    (A B C den : ℤ) :
    (∑ r ∈ Icc lo hi,
      ∑ s ∈ (stripInterval (lower.num r) (upper.num r) lower.d upper.d).filter
        (fun s => ∀ z ∈ tests, 0 ≤ z.1 * r + z.2.1 * s + z.2.2),
        ((A * r + B * s + C : ℤ) : ℚ) / (den : ℚ)) =
      fastRegionSum lo hi lower upper tests A B C den := by
  classical
  let cuts := regionSplit tests
  let lows := regionFamily lower cuts.lower
  let highs := regionFamily upper cuts.upper
  rw [fastRegionSum, ← polygon_sum_rat]
  conv_rhs => rw [polygonRows, sum_filter]
  apply sum_congr rfl
  intro r _
  let cols := (stripInterval (lower.num r) (upper.num r) lower.d upper.d).filter
    (fun s => ∀ z ∈ tests, 0 ≤ z.1 * r + z.2.1 * s + z.2.2)
  have hcol (s : ℤ) : s ∈ cols ↔
      (∀ z ∈ cuts.rows, 0 ≤ z.1 * r + z.2) ∧ s ∈ polygonColumns lows highs r := by
    rw [mem_filter, mem_stripInterval lower.d_pos upper.d_pos, region_split_iff,
      mem_polygonColumns]
    rw [region_family_forall lower cuts.lower (fun x => x.num r ≤ s * x.d),
      region_family_forall upper cuts.upper (fun x => s * x.d ≤ x.num r)]
    tauto
  change (∑ s ∈ cols, _) = _
  by_cases hrow : ∀ z ∈ cuts.rows, 0 ≤ z.1 * r + z.2
  · have hcols : cols = polygonColumns lows highs r := by
      ext s
      exact (hcol s).trans (and_iff_right hrow)
    rw [ite_eq_left hrow, hcols]
  · rw [ite_eq_right hrow]
    exact sum_eq_zero fun s hs => False.elim (hrow ((hcol s).mp hs).1)

section

attribute [-instance] Int.instConditionallyCompleteLinearOrder

/-- The carry sum in rational arithmetic, with both coordinates indexed by progressions. -/
def carrySumRat (D I J B a b N : ℤ) : ℚ :=
  let A := B + 1
  let C := J + 1
  let g : ℤ := Int.gcd a b
  let d : ℤ := Int.gcd C g
  let e : ℤ := Int.gcd A d
  if e ∣ N then
    let q := d / e
    let m := g / d
    let w0 := ((N / e) * carryInv (A / e) q) % q
    let inv := carryInv (C / d) m
    let t0 := (inv * ((N - A * w0) / d)) % m
    let p := (-inv * (A / e)) % m
    let left := -((w0 - B / 2) / q)
    let right := (B - 1 - w0) / q
    ∑ r ∈ Icc left right,
      ∑ s ∈ Icc (-((t0 + p * r) / m)) ((N / J - (t0 + p * r)) / m),
        lineWeightRat D I J a b (N - A * (w0 + q * r)) (t0 + p * r + m * s)
  else 0

/-- Evaluate the line estimate for a single width pattern over the rationals. -/
def patternTermRat (N : ℤ) (m i j l : ℕ) : ℚ :=
  carrySumRat (2 ^ m) (2 ^ i) (2 ^ j) (2 ^ l) (2 ^ (m - j) - 1) (2 ^ (i - j) - 1) N

/-- Evaluate the weighted line estimate using only the active largest widths. -/
def estimateThroughRat (N M : ℕ) : ℚ :=
  let active := (Icc 1 M).filter fun m => 4 ^ m ≤ 2 * N ∧ N < 4 * 4 ^ m
  ∑ m ∈ active, ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 (min i (m - 1)), ∑ l ∈ Icc 1 j,
    (placementWeight m i j l : ℚ) * patternTermRat N m i j l

end

private theorem carrySum_rational (D I J B a b N : ℤ)
    (hD : 0 < D) (hI : 0 < I) (hJ : 1 ≤ J) (hB : 0 < B)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    (∑ w ∈ Ico (B / 2) B, lineSum D I J a b (N - (B + 1) * w)) =
      (carrySumRat D I J B a b N : ℝ) := by
  simp only [lineSum, carry_reindex D I J B a b N hD hI hJ hB ha, carrySumRat]
  split_ifs
  · simp only [Rat.cast_sum, lineTerm_rational D I J a b _ _ ha hb hba]
  · exact Rat.cast_zero.symm

/-- The rational carry evaluator gives the original estimate for a valid width pattern. -/
theorem patternTerm_rational (N : ℤ) (m i j l : ℕ)
    (hl : 1 ≤ l) (hji : j ≤ i) (him : i ≤ m) (hjm : j < m) :
    patternTerm N m i j l = (patternTermRat N m i j l : ℝ) := by
  have hhalf : (2 : ℤ) ^ l / 2 = (2 : ℤ) ^ (l - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    simp [pow_succ]
  have ha : 0 < (2 : ℤ) ^ (m - j) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by decide) (by omega))
  have hb : 0 ≤ (2 : ℤ) ^ (i - j) - 1 := sub_nonneg.mpr (one_le_pow₀ (by decide))
  have hba : (2 : ℤ) ^ (i - j) - 1 ≤ (2 : ℤ) ^ (m - j) - 1 :=
    sub_le_sub_right (pow_right_mono₀ (by decide : (1 : ℤ) ≤ 2) (by omega)) 1
  rw [patternTerm, ← hhalf, patternTermRat]
  exact carrySum_rational (2 ^ m) (2 ^ i) (2 ^ j) (2 ^ l) _ _ N
    (by positivity) (by positivity) (one_le_pow₀ (by decide)) (by positivity) ha hb hba

/-- The rational active-width sum equals the real weighted estimate through any cutoff. -/
theorem estimateThrough_rational (N M : ℕ) :
    estimateThrough N M = (estimateThroughRat N M : ℝ) := by
  rw [BinarySquares.line_support]
  unfold weighted estimateThroughRat
  rw [Rat.cast_sum, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : 4 ^ m ≤ 2 * N ∧ N < 4 * 4 ^ m
  · simp only [ite_eq_left hm, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
      placementWeight, placements]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
    rw [mem_Icc] at hi hj hl
    rw [patternTerm_rational N m i j l hl.1 (by omega) hi.2 (by omega)]
  · simp only [ite_eq_right hm, mul_zero, sum_const_zero]

/-!
The one-width exceptional formula supplies the exact integer correction.
Add the rational estimate for the remaining patterns, dividing the line
part by 24 when counting unordered representations.
-/

/-- The exceptional contribution from the unique possible longest width. -/
private noncomputable def peakCorrectionNat (sorted : Bool) (N : ℕ) : ℕ :=
  if N = 0 then 1 else if N < 4 then 0 else
    let m := Nat.log 4 N
    sparseBlockCount sorted 4 m N +
      (if sorted then 1 else 4) * ∑ z ∈ shortList N m, sparseBlockCount sorted 3 m (N - z)

/-- The exact exceptional correction plus the rational mixed-width estimate. -/
noncomputable def rationalEstimate (sorted : Bool) (N : ℕ) : ℚ :=
  let mixed := estimateThroughRat N (cutoff N)
  (peakCorrectionNat sorted N : ℚ) + (if sorted then mixed / 24 else mixed)

/-- Casting the rational estimate gives the original real coefficient estimate. -/
theorem rational_estimate_eq (sorted : Bool) (N : ℕ) :
    (rationalEstimate sorted N : ℝ) = coefficientEstimate sorted N := by
  have hcorrection : shortExceptional sorted N = peakCorrectionNat sorted N :=
    (short_exceptional_eq sorted N).trans (peak_exceptional sorted N)
  unfold rationalEstimate coefficientEstimate
  rw [hcorrection, estimateThrough_rational]
  cases sorted <;> simp

/-- Both rational estimates inherit the explicit finite error bounds. -/
theorem rational_error (N : ℕ) :
    |((allFour N).card : ℝ) - (rationalEstimate false N : ℝ)| ≤
      480 * (cutoff N : ℝ) * 2 ^ cutoff N ∧
    |((sortedFour N).card : ℝ) - (rationalEstimate true N : ℝ)| ≤
      20 * (cutoff N : ℝ) * 2 ^ cutoff N := by
  simpa only [rational_estimate_eq] using coefficient_error N

open Filter Topology in
/-- Both rational estimates divided by their corresponding counts tend to one. -/
theorem rational_limit :
    Tendsto (fun N => (rationalEstimate false N : ℝ) / (allFour N).card) atTop (𝓝 1) ∧
    Tendsto (fun N => (rationalEstimate true N : ℝ) / (sortedFour N).card) atTop (𝓝 1) := by
  simpa only [rational_estimate_eq] using coefficient_limit

end BinarySquares.Line

#print axioms BinarySquares.Line.mem_polygonRows
#print axioms BinarySquares.Line.mem_polygonColumns
#print axioms BinarySquares.Line.mem_polygonColumns_value
#print axioms BinarySquares.Line.polygon_compare_test
#print axioms BinarySquares.Line.polygon_select_tests
#print axioms BinarySquares.Line.polygon_sum
#print axioms BinarySquares.Line.polygon_sum_rat
#print axioms BinarySquares.Line.lineTerm_rational
#print axioms BinarySquares.Line.carry_reindex
#print axioms BinarySquares.Line.pattern_support
#print axioms BinarySquares.Line.region_sum
#print axioms BinarySquares.Line.patternTerm_rational
#print axioms BinarySquares.Line.estimateThrough_rational
#print axioms BinarySquares.Line.rational_estimate_eq
#print axioms BinarySquares.Line.rational_error
#print axioms BinarySquares.Line.rational_limit

namespace BinarySquares.Line

open Finset

/-- Evaluate the affine weight, dividing once by its positive denominator. -/
def NineForm.value (w : NineForm) (r s : ℤ) : ℚ :=
  ((w.a * r + w.b * s + w.c : ℤ) : ℚ) / (w.d : ℚ)

/-- Minimum of the nine affine weights, clipped at zero and subject to extra tests. -/
noncomputable def nineMin (forms : Fin 9 → NineForm) (tests : List (ℤ × ℤ × ℤ))
    (r s : ℤ) : ℚ :=
  if ∀ z ∈ tests, 0 ≤ z.1 * r + z.2.1 * s + z.2.2 then
    max 0 (univ.inf' univ_nonempty fun i => (forms i).value r s)
  else 0

end BinarySquares.Line

/-!
# Evaluating the four binary square estimates without enumerating the carries

Research directed by Baris Ari at BarisLabs. OpenAI Codex agents developed the proofs.
The question follows Conjecture 14 on p. 18:13 of the MFCS 2018 paper.
-/

/-!
# Summing the positive minimum of nine affine weights

Partition the points by their first minimum. Each piece keeps the extra tests,
the nonnegative part of the selected weight and the comparisons against the
other weights. Clear positive denominators and shift strict integer tests by
one. After exchanging the finite sums, each piece is one `fastRegionSum`.
-/

namespace BinarySquares.Line

open Finset

/-- The integer test gives the requested rational comparison at a point. -/
private theorem nine_compare_test (x y : NineForm) (r s : ℤ) (strict : Bool) :
    0 ≤ (nineCompareTest x y strict).1 * r + (nineCompareTest x y strict).2.1 * s +
        (nineCompareTest x y strict).2.2 ↔
      if strict then y.value r s < x.value r s else y.value r s ≤ x.value r s := by
  unfold NineForm.value
  rw [← select_cross_compare _ _ _ _ x.pos y.pos strict]
  simp only [nineCompareTest]
  ring_nf

/-- Passing every test means the selected weight is feasible and first among the minima. -/
private theorem nine_piece_iff (forms : Fin 9 → NineForm) (tests : List (ℤ × ℤ × ℤ))
    (i : Fin 9) (r s : ℤ) :
    (∀ z ∈ ninePiece forms tests i, 0 ≤ z.1 * r + z.2.1 * s + z.2.2) ↔
      (∀ z ∈ tests, 0 ≤ z.1 * r + z.2.1 * s + z.2.2) ∧ 0 ≤ (forms i).value r s ∧
      (∀ j, (forms i).value r s ≤ (forms j).value r s) ∧
        (∀ j, j < i → (forms i).value r s < (forms j).value r s) := by
  simp only [ninePiece, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
    List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, nine_compare_test,
    decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · have hd : (0 : ℚ) < (forms i).d := by exact_mod_cast (forms i).pos
    rw [NineForm.value, le_div_iff₀ hd, zero_mul]
    norm_cast
  · constructor
    · intro h
      refine ⟨fun j => ?_, fun j hj => by simpa only [ite_eq_left hj] using h j hj.ne⟩
      by_cases he : j = i
      · simp [he]
      · have hj := h j he
        split at hj
        · exact hj.le
        · exact hj
    · intro h j _
      split
      · exact h.2 j ‹j < i›
      · exact h.1 j

/-- Exactly the nonnegative first minimum contributes a weight at each feasible point. -/
private theorem nine_min_point (forms : Fin 9 → NineForm) (tests : List (ℤ × ℤ × ℤ))
    (r s : ℤ) :
    nineMin forms tests r s = ∑ i : Fin 9,
      if ∀ z ∈ ninePiece forms tests i, 0 ≤ z.1 * r + z.2.1 * s + z.2.2 then
        (forms i).value r s else 0 := by
  classical
  by_cases ht : ∀ z ∈ tests, 0 ≤ z.1 * r + z.2.1 * s + z.2.2
  · obtain ⟨i, hi, huniq⟩ := first_minimum (fun j => (forms j).value r s)
    have hmin : (univ.inf' univ_nonempty fun j => (forms j).value r s) =
        (forms i).value r s :=
      (inf'_le _ (mem_univ i)).antisymm (le_inf' _ _ fun j _ => hi.1 j)
    rw [sum_eq_single i, nineMin, ite_eq_left ht, hmin]
    · rw [max_def]
      refine if_congr ?_ rfl rfl
      rw [nine_piece_iff, and_iff_right ht, and_iff_left hi]
    · intro j _ hj
      exact ite_eq_right fun h => hj (huniq j ((nine_piece_iff forms tests j r s).mp h).2.2)
    · simp
  · simp only [nineMin, ht, ite_false, nine_piece_iff, false_and, sum_const_zero]

/-- The fast region sum equals the direct sum of clipped minima on the strip. -/
theorem nine_min_sum (lo hi : ℤ) (lower upper : PolygonBound) (forms : Fin 9 → NineForm)
    (tests : List (ℤ × ℤ × ℤ)) :
    (∑ r ∈ Icc lo hi, ∑ s ∈ stripInterval (lower.num r) (upper.num r) lower.d upper.d,
      nineMin forms tests r s) = fastNineSum lo hi lower upper forms tests := by
  classical
  simp_rw [nine_min_point, sum_comm (t := (univ : Finset (Fin 9)))]
  unfold fastNineSum
  refine sum_congr rfl fun i _ => ?_
  simpa only [NineForm.value, sum_filter] using
    region_sum lo hi lower upper (ninePiece forms tests i)
      (forms i).a (forms i).b (forms i).c (forms i).d

/-!
# Affine endpoint differences for four binary squares

For A290335 and A298731, substitute the two carry progressions into the endpoint
numerators. A coordinate with zero slope repeats the middle interval and instead
adds its two integer width tests. The least upper endpoint minus the greatest
lower endpoint is the minimum of the nine pairwise differences.
-/

private def affineValue (F : Affine) (r s : ℤ) : ℤ := F.1 * r + F.2.1 * s + F.2.2

/-- Scaling all three coefficients scales the evaluated numerator. -/
private theorem affine_scale (c : ℤ) (F : Affine) (r s : ℤ) :
    affineValue (affineScale c F) r s = c * affineValue F r s := by
  simp only [affineValue, affineScale]
  ring

/-- Subtracting affine forms subtracts their values. -/
private theorem affine_sub (F G : Affine) (r s : ℤ) :
    affineValue (affineSub F G) r s = affineValue F r s - affineValue G r s := by
  simp only [affineValue, affineSub]
  ring

/-- Zero slopes give a constant numerator. -/
private theorem affine_const (c r s : ℤ) : affineValue (0, 0, c) r s = c := by
  simp [affineValue]

/-- The weight is the affine numerator divided by the prescribed denominator. -/
private theorem toNineForm_value (F : Affine) (d : ℤ) (hd : 0 < d) (r s : ℤ) :
    (toNineForm F d hd).value r s = (affineValue F r s : ℚ) / (d : ℚ) := rfl

/-- Clearing the two positive denominators gives the exact endpoint difference. -/
private theorem gap_sub_value (U L : NineForm) (r s : ℤ) :
    (gapSub U L).value r s = U.value r s - L.value r s := by
  have hU : (U.d : ℚ) ≠ 0 := by exact_mod_cast U.pos.ne'
  have hL : (L.d : ℚ) ≠ 0 := by exact_mod_cast L.pos.ne'
  simp only [gapSub, toNineForm_value, affine_scale, affine_sub, Int.cast_sub, Int.cast_mul]
  simp only [affineValue, NineForm.value]
  push_cast
  field_simp

/-- Substitution into both affine numerators recovers the original carry expressions. -/
private theorem carry_numerators (J B a N w0 q t0 p m r s : ℤ) :
    let S := N - (B + 1) * (w0 + q * r) - J * (t0 + p * r + m * s)
    let f := t0 + p * r + m * s - S
    let F := carryNumerators J B a N w0 q t0 p m
    affineValue F.1 r s = f ∧ affineValue F.2 r s = a * S - f := by
  simp only [carryNumerators, affineSub, affineScale, affineValue]
  constructor <;> ring

/-- The two integer tests enforce the half-open bounds for a constant coordinate. -/
private theorem endpoint_tests (F : Affine) (k a W r s : ℤ) :
    (∀ z ∈ endpointTests F k a W, 0 ≤ affineValue z r s) ↔
      lineSlopeOK (affineValue F r s) k a W := by
  by_cases hk : k = 0
  · subst k
    simp [endpointTests, lineSlopeOK, affine_scale, affine_sub, affine_const]
    omega
  · simp [endpointTests, lineSlopeOK, hk]

/-- Intersect the current endpoints with the new bounds, repeating the middle pair at zero. -/
private theorem endpoint_clip (R : ℚ × ℚ) (I : ℤ) (F : Affine) (k a W r s : ℤ)
    (hk : 0 ≤ k) (hl : (I : ℚ) / 2 ≤ R.1) (hu : R.2 ≤ (I : ℚ)) :
    lineClipRat R (affineValue F r s) k a W =
      (max R.1 ((endpointPair I F k a W).1.value r s),
        min R.2 ((endpointPair I F k a W).2.value r s)) := by
  rcases hk.eq_or_lt with h | h
  · subst k
    rcases R with ⟨lo, hi⟩
    simp [lineClipRat, endpointPair, middlePair, NineForm.value, max_eq_left hl,
      min_eq_left hu]
  · simp only [lineClipRat, ite_eq_right h.ne', endpointPair, dite_eq_left h, toNineForm_value,
      affine_scale, affine_sub, affine_const, lineLowerEndpoint, lineUpperEndpoint]

/-- The smallest pairwise gap uses the least upper and greatest lower endpoints. -/
private theorem inf_gap (U L : Fin 3 → ℚ) :
    (univ.inf' univ_nonempty fun i => U (gapIndex i).1 - L (gapIndex i).2) =
      min (min (U 0) (U 1)) (U 2) - max (max (L 0) (L 1)) (L 2) := by
  refine eq_of_forall_le_iff fun x => ?_
  rw [le_inf'_iff]
  simp only [mem_univ, true_implies]
  rw [← gapIndex.symm.forall_congr_right]
  simp only [Equiv.apply_symm_apply, Prod.forall, le_sub_iff_add_le, add_max, le_min_iff,
    max_le_iff, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  tauto

/-- The nine affine gaps with their constant-coordinate tests give the rational line length. -/
theorem nine_endpoints (D I J B a b N w0 q t0 p m r s : ℤ) (hb : 0 ≤ b) (hba : b ≤ a) :
    lineLengthRat D I J a b (N - (B + 1) * (w0 + q * r)) (t0 + p * r + m * s) =
      nineMin (gapForms D I J B a b N w0 q t0 p m) (gapTests D I J B a b N w0 q t0 p m) r s := by
  let n := N - (B + 1) * (w0 + q * r)
  let t := t0 + p * r + m * s
  let S := n - J * t
  let f := t - S
  let F := carryNumerators J B a N w0 q t0 p m
  let R := linePairs D I J B a b N w0 q t0 p m
  let L (i : Fin 3) := (R i).1.value r s
  let U (i : Fin 3) := (R i).2.value r s
  have hnums := carry_numerators J B a N w0 q t0 p m r s
  have hF : affineValue F.1 r s = f := hnums.1
  have hG : affineValue F.2 r s = a * S - f := hnums.2
  have hL : L 0 = (I : ℚ) / 2 := by simp [L, R, linePairs, middlePair, NineForm.value]
  have hU : U 0 = (I : ℚ) := by simp [U, R, linePairs, middlePair, NineForm.value]
  -- Each clip preserves the bounds supplied by the middle coordinate.
  have hclip₁ : lineClipRat ((I : ℚ) / 2, I) f b a D =
      (max (L 0) (L 1), min (U 0) (U 1)) := by
    rw [← hF, endpoint_clip _ I F.1 b a D r s hb le_rfl le_rfl, ← hL, ← hU]
    rfl
  have hclip₂ : lineEndpointsRat D I J a b n t =
      (max (max (L 0) (L 1)) (L 2), min (min (U 0) (U 1)) (U 2)) := by
    change lineClipRat (lineClipRat ((I : ℚ) / 2, I) f b a D) (a * S - f) (a - b) a J = _
    rw [hclip₁, ← hG]
    exact endpoint_clip _ I F.2 (a - b) a J r s (sub_nonneg.mpr hba)
      (by rw [← hL]; exact le_max_left _ _) (by rw [← hU]; exact min_le_left _ _)
  have htests : (∀ z ∈ gapTests D I J B a b N w0 q t0 p m, 0 ≤ affineValue z r s) ↔
      lineSlopeOK f b a D ∧ lineSlopeOK (a * S - f) (a - b) a J := by
    change (∀ z ∈ endpointTests F.1 b a D ++ endpointTests F.2 (a - b) a J,
      0 ≤ affineValue z r s) ↔ _
    rw [List.forall_mem_append, endpoint_tests, endpoint_tests, hF, hG]
  have hgap (i : Fin 9) :
      (gapForms D I J B a b N w0 q t0 p m i).value r s =
        U (gapIndex i).1 - L (gapIndex i).2 := gap_sub_value _ _ r s
  change lineLengthRat D I J a b n t = _
  unfold affineValue at htests
  simp only [lineLengthRat, nineMin, htests, hgap, inf_gap U L, hclip₂, f, S]

/-!
# Polygon coordinates for the rational four-square carry sum

The column interval is the integer strip obtained by clearing its positive denominator.
The carry congruence holds on the whole parameter lattice, so its density can be
factored out of the two finite sums.
-/

/-- Express the rational carry sum over its clipped lattice with constant density. -/
theorem carry_coordinates (D I J B a b N : ℤ) (ha : 0 < a) :
    let A := B + 1
    let C := J + 1
    let g : ℤ := Int.gcd a b
    let d : ℤ := Int.gcd C g
    let e : ℤ := Int.gcd A d
    carrySumRat D I J B a b N =
      if e ∣ N then
        let q := d / e
        let m := g / d
        let w0 := ((N / e) * carryInv (A / e) q) % q
        let inv := carryInv (C / d) m
        let t0 := (inv * ((N - A * w0) / d)) % m
        let p := (-inv * (A / e)) % m
        let left := -((w0 - B / 2) / q)
        let right := (B - 1 - w0) / q
        if hm : 0 < m then
          let lower : PolygonBound := ⟨-p, -t0, m, hm⟩
          let upper : PolygonBound := ⟨-p, N / J - t0, m, hm⟩
          (Int.gcd a b : ℚ) / (a : ℚ) *
            ∑ r ∈ Icc left right,
              ∑ s ∈ stripInterval (lower.num r) (upper.num r) lower.d upper.d,
                lineLengthRat D I J a b (N - A * (w0 + q * r)) (t0 + p * r + m * s)
        else 0
      else 0 := by
  intro A C g d e
  by_cases hN : e ∣ N
  · have hg : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left b ha.ne')
    have hd : 0 < d := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right C hg.ne')
    have he : 0 < e := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right A hd.ne')
    let q := d / e
    let m := g / d
    let w0 := ((N / e) * carryInv (A / e) q) % q
    let inv := carryInv (C / d) m
    let t0 := (inv * ((N - A * w0) / d)) % m
    let p := (-inv * (A / e)) % m
    have hq : 0 < q := Int.ediv_pos_of_pos_of_dvd hd he.le (Int.gcd_dvd_right A d)
    have hm : 0 < m := Int.ediv_pos_of_pos_of_dvd hg hd.le (Int.gcd_dvd_right C g)
    let lower : PolygonBound := ⟨-p, -t0, m, hm⟩
    let upper : PolygonBound := ⟨-p, N / J - t0, m, hm⟩
    have hcols (r : ℤ) :
        Icc (-((t0 + p * r) / m)) ((N / J - (t0 + p * r)) / m) =
          stripInterval (lower.num r) (upper.num r) lower.d upper.d := by
      ext s
      change _ ↔ s ∈ stripInterval (-p * r + -t0) (-p * r + (N / J - t0)) m m
      rw [mem_Icc, mem_stripInterval hm hm, Int.neg_le_iff,
        Int.le_ediv_iff_mul_le hm, Int.le_ediv_iff_mul_le hm]
      simp only [neg_mul]
      omega
    have hdvd (r s : ℤ) :
        g ∣ N - A * (w0 + q * r) - C * (t0 + p * r + m * s) := by
      apply (carry_pairs hg hN).mpr
      refine ⟨(r, s), ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨r', s'⟩ ⟨hr, hs⟩
      change w0 + q * r = w0 + q * r' at hr
      change t0 + p * r + m * s = t0 + p * r' + m * s' at hs
      have hre : r = r' := mul_left_cancel₀ hq.ne' (add_left_cancel hr)
      subst r'
      rw [mul_left_cancel₀ hm.ne' (add_left_cancel hs)]
    unfold carrySumRat
    rw [ite_eq_left hN, ite_eq_left hN, dite_eq_left hm]
    simp only [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [hcols r]
    refine sum_congr rfl fun s _ => ?_
    have hsign : t0 + p * r + m * s - (N - A * (w0 + q * r) -
        J * (t0 + p * r + m * s)) =
        -(N - A * (w0 + q * r) - C * (t0 + p * r + m * s)) := by
      dsimp [C]
      ring
    unfold lineWeightRat
    rw [hsign, ite_eq_left ((hdvd r s).neg_right)]
  · unfold carrySumRat
    rw [ite_eq_right hN, ite_eq_right hN]

/-!
The carry coordinates remove the congruence check and expose the integer strip.
On that strip the nine affine gaps reduce the weighted carry sum to polygon sums.
The active-width sum has exactly the width inequalities needed for the endpoints.
-/

/-- The polygon recurrences preserve the rational carry sum for admissible slopes. -/
theorem fastCarrySum_eq (D I J B a b N : ℤ) (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    fastCarrySum D I J B a b N = carrySumRat D I J B a b N := by
  simp only [carry_coordinates D I J B a b N ha, fastCarrySum]
  split_ifs <;> try rfl
  rw [← nine_min_sum]
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  exact (nine_endpoints D I J B a b N _ _ _ _ _ r s hb hba).symm

/-- The fast mixed-width estimate agrees with the rational sum at every cutoff. -/
theorem fastEstimateThrough_eq (N M : ℕ) : fastEstimateThrough N M = estimateThroughRat N M := by
  unfold fastEstimateThrough estimateThroughRat
  refine sum_congr rfl fun m _ => sum_congr rfl fun i hi => ?_
  refine sum_congr rfl fun j hj => sum_congr rfl fun l _ => ?_
  rw [mem_Icc] at hi hj
  have ha : 0 < (2 : ℤ) ^ (m - j) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by decide) (by omega))
  have hb : 0 ≤ (2 : ℤ) ^ (i - j) - 1 := sub_nonneg.mpr (one_le_pow₀ (by decide))
  have hba : (2 : ℤ) ^ (i - j) - 1 ≤ (2 : ℤ) ^ (m - j) - 1 :=
    sub_le_sub_right (pow_right_mono₀ (by decide : (1 : ℤ) ≤ 2) (by omega)) 1
  rw [patternTermRat, fastCarrySum_eq _ _ _ _ _ _ _ ha hb hba]

/-!
# Executable sparse coefficients for exceptional binary square sums

Multiply the numerator factors as lists of signed monomials. The reciprocal
kernel is additive in the numerator, so repeated degrees can be retained in the
lists. Compute its binomial using the descending factorial and divide by the
factorial of the number of entries minus one.
-/

open Polynomial

/-- Interpret the monomial list as a polynomial with equal degrees added together. -/
private noncomputable def blockPolyOfTerms (xs : List BlockTerm) : Polynomial ℤ :=
  (xs.map fun x => monomial x.1 x.2).sum

/-- Distribution on lists agrees with multiplication of polynomials. -/
private theorem block_poly_mul (xs ys : List BlockTerm) :
    blockPolyOfTerms (blockMul xs ys) = blockPolyOfTerms xs * blockPolyOfTerms ys := by
  simp only [blockPolyOfTerms, blockMul, List.flatMap_def, List.map_flatten,
    List.sum_flatten, List.map_map, Function.comp_def, ← monomial_mul_monomial,
    List.sum_map_mul_left, List.sum_map_mul_right]

/-- The list product represents the finite product of its factors. -/
private theorem block_poly_product (f : ℕ → List BlockTerm) (h : ℕ) :
    blockPolyOfTerms (blockProduct f h) = ∏ i ∈ range h, blockPolyOfTerms (f i) := by
  induction h with
  | zero => simp [blockProduct, blockPolyOfTerms, monomial_zero_left]
  | succ h ih => rw [blockProduct, block_poly_mul, ih, prod_range_succ]

/-- A two-term list represents the numerator's binomial factor. -/
private theorem block_poly_binomial (k : ℕ) :
    blockPolyOfTerms [(0, 1), (k, -1)] = 1 - X ^ k := by
  simp [blockPolyOfTerms, monomial_one_right_eq_X_pow, sub_eq_add_neg]

/-- The periodic geometric factor is represented by its degree progression. -/
private theorem block_poly_geom (step count : ℕ) :
    blockPolyOfTerms ((List.range count).map fun j => (step * j, 1)) =
      ∑ j ∈ range count, (X : Polynomial ℤ) ^ (step * j) := by
  have hrange : (List.range count).toFinset = range count := by ext j; simp
  simp only [blockPolyOfTerms, List.map_map, ← List.sum_toFinset _ List.nodup_range, hrange,
    Function.comp_apply, monomial_one_right_eq_X_pow]

/-- The two numerator representations agree for any number of entries. -/
private theorem block_numerator_terms (sorted : Bool) (h L : ℕ) :
    blockPolyOfTerms (blockNumeratorTerms sorted h L) = numerator sorted h L := by
  cases sorted <;>
    simp [blockNumeratorTerms, numerator, block_poly_mul, block_poly_product,
      block_poly_binomial, block_poly_geom]

/-- The descending factorial evaluates the usual binomial. -/
private theorem block_choose_eq (n k : ℕ) : blockChoose n k = n.choose k := by
  rw [blockChoose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

/-- Sparse extraction is a polynomial sum linear in the coefficient at each degree. -/
private theorem block_sparse_coeff (Q : Polynomial ℤ) (p h n : ℕ) :
    sparseCoeff Q p h n = Q.sum (fun k c => c * blockCoeffWeight p h n k) := by
  simp only [sparseCoeff, Polynomial.sum_def, blockCoeffWeight, block_choose_eq, mul_ite, mul_zero]

/-- Applying the reciprocal kernel to the list agrees with applying it to its polynomial. -/
private theorem block_terms_coeff (p h n : ℕ) (xs : List BlockTerm) :
    (blockPolyOfTerms xs).sum (fun k c => c * blockCoeffWeight p h n k) =
      (xs.map fun x => x.2 * blockCoeffWeight p h n x.1).sum := by
  induction xs with
  | nil => simp [blockPolyOfTerms]
  | cons x xs ih =>
    simp only [blockPolyOfTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Polynomial.sum_monomial_index (n := x.1) x.2
        (fun k c => c * blockCoeffWeight p h n k) (zero_mul _), ih]

/-- The executable block evaluator agrees with the sparse polynomial count. -/
theorem fastBlockCount_eq (sorted : Bool) (h m n : ℕ) :
    fastBlockCount sorted h m n = sparseBlockCount sorted h m n := by
  simp only [fastBlockCount, sparseBlockCount, ← block_numerator_terms,
    block_sparse_coeff, block_terms_coeff]

/-!
# A computable test for the shorter residue candidates

The two copies in a positive binary square have equal width. Half the
binary length gives that width, and one division recovers the only possible
block. Checking its size and rebuilding the candidate replaces the
existential test in the shorter-summand filter.
-/

/-- The half-length test recognises exactly zero and the positive binary squares. -/
private theorem short_width_test (z : ℕ) :
    shortWidthTest z ((Nat.digits 2 z).length / 2) ↔ z = 0 ∨ Positive z := by
  unfold shortWidthTest
  apply or_congr_right
  constructor
  · rintro ⟨hz, hw, hx⟩
    exact ⟨hz, _, _, hw, hx⟩
  · rintro ⟨hz, w, x, hw, hlo, hhi, hmul⟩
    have hb : 1 < (2 : ℕ) := by decide
    have hxl := (Nat.lt_digits_length_iff hb x).mpr hlo
    have hxu := (Nat.digits_length_le_iff hb x).mpr hhi
    have hx : (Nat.digits 2 x).length = w := by omega
    -- Repeating a canonical block doubles its binary length.
    have hd : Nat.digits 2 z = Nat.digits 2 x ++ Nat.digits 2 x := by
      rw [hmul, Nat.digits_append_digits (by decide), hx, Nat.mul_add, Nat.mul_one, Nat.add_comm,
        Nat.mul_comm x (2 ^ w)]
    have hwidth : (Nat.digits 2 z).length / 2 = w := by
      rw [hd, List.length_append, hx]
      omega
    rw [hwidth, hmul, Nat.mul_div_cancel _ (Nat.zero_lt_succ _)]
    exact ⟨hmul ▸ hz, hw, hlo, hhi, rfl⟩

/-- The executable filter returns exactly the shorter summands of the reference filter. -/
theorem fastShortList_eq (N m : ℕ) : fastShortList N m = shortList N m := by
  classical
  ext z
  simp only [fastShortList, shortList, mem_filter, short_width_test]
  rfl

/-!
The peak exceptional contribution uses the finite coefficient and residue evaluators.
Adding it to the fast mixed-width sum preserves the coefficient estimate and hence
both of its error guarantees.
-/

/-- The fast exceptional evaluator gives the exact contribution. -/
theorem fastCorrection_eq (sorted : Bool) (N : ℕ) :
    fastCorrection sorted N = exceptional (fourSet sorted N) := by
  simp only [fastCorrection, fastShortList_eq, fastBlockCount_eq, peak_exceptional]

/-- Casting the fast estimate recovers the original real coefficient estimate. -/
theorem fastEstimate_eq (sorted : Bool) (N : ℕ) :
    (fastEstimate sorted N : ℝ) = coefficientEstimate sorted N := by
  unfold fastEstimate coefficientEstimate
  rw [fastCorrection_eq, short_exceptional_eq, fastEstimateThrough_eq, estimateThrough_rational]
  cases sorted <;> simp

/-- The fast ordered and unordered estimates satisfy the explicit finite error bounds. -/
theorem fast_error (N : ℕ) :
    |((allFour N).card : ℝ) - (fastEstimate false N : ℝ)| ≤
      480 * (cutoff N : ℝ) * 2 ^ cutoff N ∧
    |((sortedFour N).card : ℝ) - (fastEstimate true N : ℝ)| ≤
      20 * (cutoff N : ℝ) * 2 ^ cutoff N := by
  simpa only [fastEstimate_eq] using coefficient_error N

open Filter Topology in
/-- The ratios of both fast estimates to their corresponding counts tend to one. -/
theorem fast_limit :
    Tendsto (fun N => (fastEstimate false N : ℝ) / (allFour N).card) atTop (𝓝 1) ∧
    Tendsto (fun N => (fastEstimate true N : ℝ) / (sortedFour N).card) atTop (𝓝 1) := by
  simpa only [fastEstimate_eq] using coefficient_limit

end BinarySquares.Line

#print axioms BinarySquares.Line.nine_min_sum
#print axioms BinarySquares.Line.nine_endpoints
#print axioms BinarySquares.Line.carry_coordinates
#print axioms BinarySquares.Line.fastCarrySum_eq
#print axioms BinarySquares.Line.fastEstimateThrough_eq
#print axioms BinarySquares.Line.fastBlockCount_eq
#print axioms BinarySquares.Line.fastShortList_eq
#print axioms BinarySquares.Line.fastCorrection_eq
#print axioms BinarySquares.Line.fastEstimate_eq
#print axioms BinarySquares.Line.fast_error
#print axioms BinarySquares.Line.fast_limit
