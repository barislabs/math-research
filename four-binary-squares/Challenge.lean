module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi

/-!
# Estimates for the number of sums of four binary squares

A binary square is zero or a natural number whose canonical binary expansion
consists of two equal blocks. The ordered count includes all four-tuples of
binary squares with sum `N`. The unordered count takes the nondecreasing
tuple in each permutation class. Zero and repeated summands are allowed.

For the rational estimators defined below, the first theorem gives
absolute errors at most `480 M 2^M` and `20 M 2^M` for the ordered and unordered
counts respectively, where `M = Nat.log 4 (2 * N)`. The second theorem states
that the ratios of the estimates to their counts tend to one.

The estimator counts the cases with three or four maximum-width blocks exactly.
For the remaining width patterns it sums rational weights of affine strips
using the Euclidean floor-moment recurrence.

The question appears after Conjecture 14 of Madhusudan, Nowotka, Rajasekaran
and Shallit (MFCS 2018, p. 18:13, DOI 10.4230/LIPIcs.MFCS.2018.18).
The sequences are OEIS A290335 (ordered) and A298731 (unordered).
-/

@[expose] public section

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

namespace BinarySquares

open scoped Classical

/-- A binary square with the zero convention of both count sequences. -/
def LiteralSquare (n : ℕ) : Prop :=
  n = 0 ∨ ∃ t : List ℕ, (Nat.digits 2 n).reverse = (1 :: t) ++ (1 :: t)

/-- All ordered representations, permitting zero and repeated binary squares. -/
noncomputable def allFour (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.range (N + 1)).filter fun f =>
    (∀ i, LiteralSquare (f i)) ∧ (∑ i, f i) = N

/-- One representative of each unordered representation. -/
noncomputable def sortedFour (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (allFour N).filter Monotone

end BinarySquares

namespace BinarySquares.Line

/-- The fast ordered and unordered estimates satisfy the explicit finite error bounds. -/
theorem fast_error (N : ℕ) :
    |((allFour N).card : ℝ) - (fastEstimate false N : ℝ)| ≤
      480 * (cutoff N : ℝ) * 2 ^ cutoff N ∧
    |((sortedFour N).card : ℝ) - (fastEstimate true N : ℝ)| ≤
      20 * (cutoff N : ℝ) * 2 ^ cutoff N := by
  sorry

open Filter Topology in
/-- The ratios of both fast estimates to their corresponding counts tend to one. -/
theorem fast_limit :
    Tendsto (fun N => (fastEstimate false N : ℝ) / (allFour N).card) atTop (𝓝 1) ∧
    Tendsto (fun N => (fastEstimate true N : ℝ) / (sortedFour N).card) atTop (𝓝 1) := by
  sorry

end BinarySquares.Line
