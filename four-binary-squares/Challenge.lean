module

public import Estimator
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi

/-!
# Estimates for the number of sums of four binary squares

A binary square is zero or a natural number whose canonical binary expansion
consists of two equal blocks. The ordered count includes all four-tuples of
binary squares with sum `N`. The unordered count takes the nondecreasing
tuple in each permutation class. Zero and repeated summands are allowed.

For the estimators computed in `Estimator.lean`, the first theorem gives
absolute errors at most `480 M 2^M` and `20 M 2^M` for the ordered and unordered
counts respectively, where `M = Nat.log 4 (2 * N)`. The second theorem states
that the ratios of the estimates to their counts tend to one.

The question appears after Conjecture 14 of Madhusudan, Nowotka, Rajasekaran
and Shallit (MFCS 2018, p. 18:13, DOI 10.4230/LIPIcs.MFCS.2018.18).
The sequences are OEIS A290335 (ordered) and A298731 (unordered).
-/

@[expose] public section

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
open Filter Topology in
/-- The ratios of both fast estimates to their corresponding counts tend to one. -/
theorem fast_limit :
    Tendsto (fun N => (fastEstimate false N : ℝ) / (allFour N).card) atTop (𝓝 1) ∧
    Tendsto (fun N => (fastEstimate true N : ℝ) / (sortedFour N).card) atTop (𝓝 1) := by
  sorry

end BinarySquares.Line
