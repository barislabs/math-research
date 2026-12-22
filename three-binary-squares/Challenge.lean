module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup

/-!
# The lower density of sums of three binary squares

A positive binary square has a canonical binary expansion made of two copies of
one block. Zero also counts as a binary square, and the three summands may
repeat. Count each positive integer with such a representation once in
`[1,N]`. The first theorem bounds the liminf of this count divided by `N`
by `5/6`.

The second theorem gives the strict inequality below `9/10` from Conjecture 13
of Madhusudan, Nowotka, Rajasekaran and Shallit (MFCS 2018, p. 18:13,
DOI 10.4230/LIPIcs.MFCS.2018.18). The counting argument uses the common
modulus from their Theorem 7 across disjoint intervals.
-/

@[expose] public section

open scoped Classical

namespace BinarySquares

/-- A binary square is zero or two copies of a positive binary block of width `w`. -/
def IsSquare (n : ℕ) : Prop :=
  n = 0 ∨ ∃ w x : ℕ, 0 < w ∧ 2 ^ (w - 1) ≤ x ∧ x < 2 ^ w ∧ n = x * (2 ^ w + 1)

/-- The set of sums of three binary squares. -/
def Three : Set ℕ :=
  {n | ∃ a b c : ℕ, IsSquare a ∧ IsSquare b ∧ IsSquare c ∧ n = a + b + c}

/-- Sums of three binary squares have lower asymptotic density at most five sixths. -/
theorem three_lowerDensity_le :
    Filter.liminf (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ Three)).card : ℝ) /
      (N : ℝ)) Filter.atTop ≤ (5 : ℝ) / 6 := by
  sorry

/-- Conjecture 13 of Madhusudan, Nowotka, Rajasekaran and Shallit, MFCS 2018. -/
theorem mfcs_conjecture_13 :
    Filter.liminf (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ Three)).card : ℝ) /
      (N : ℝ)) Filter.atTop < (9 : ℝ) / 10 := by
  sorry

end BinarySquares
