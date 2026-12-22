module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Cast.Basic

/-!
# Repeated nonzero final digits of squares

In base `B ≥ 2`, a square has `j` copies of digit `a` at its end exactly when
`a * (1 + B + ⋯ + B^(j - 1))` is a square residue modulo `B^j`. The digit
lies in `1 ≤ a < B`. For each exceptional base the theorem gives a threshold
after which every nonzero digit fails. The list is `{2, 4, 6, 10, 12, 20, 28,
42, 60}`.

This is the classification conjectured by Borade and Mayle, *Square Curious
Numbers*, §6. Kiri8128 gave the same list together with local criteria and
an interval argument. The released proof establishes the needed interval
estimate and verifies the small cases in Lean.
-/

@[expose] public section

open scoped BigOperators

namespace Repdigits

/-- The length-`j` repunit in base `B`, interpreted in the integers. -/
def repunit (B j : ℕ) : ℤ := ∑ i ∈ Finset.range j, (B : ℤ) ^ i

/-- A square modulo a positive integer modulus. -/
def SquareMod (m : ℕ) (D : ℤ) : Prop := ∃ x : ℤ, x ^ 2 ≡ D [ZMOD (m : ℤ)]

/-- The nine bases for which repdigits eventually fail to be square residues. -/
def exceptional : Finset ℕ := {2, 4, 6, 10, 12, 20, 28, 42, 60}

/-- From some length onwards, every length-`j` nonzero repdigit is a nonsquare residue. -/
def EventuallyNoRepdigits (B : ℕ) : Prop := ∃ J : ℕ, 1 ≤ J ∧
  ∀ j : ℕ, J ≤ j → ∀ a : ℕ, 0 < a → a < B → ¬ SquareMod (B ^ j) ((a : ℤ) * repunit B j)

/-- The Borade–Mayle classification of the bases with a bound on square repdigit suffixes. -/
theorem classification {B : ℕ} (hB : 2 ≤ B) : EventuallyNoRepdigits B ↔ B ∈ exceptional := by
  sorry

end Repdigits
