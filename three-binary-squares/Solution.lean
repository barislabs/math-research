/-
Released under the Apache License, Version 2.0.
Source: https://github.com/barislabs/math-research/tree/a92ab57ae5aa66cd5746835c7c2ce69e50880b37
Research directed by Baris Ari at BarisLabs. The original Lean proof was developed
with OpenAI Codex agents. See the cited release for its credits and provenance.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Lower density of sums of three binary squares

Madhusudan, Nowotka, Rajasekaran and Shallit, MFCS 2018, Conjecture 13
(arXiv:1710.04247, Conjecture 15). Their MFCS Theorem 7 uses two full-width
summands modulo a common multiplier at one endpoint. Here we count the
possible residues on disjoint intervals and obtain a bound of 5/6.

Research directed by Baris Ari, BarisLabs. OpenAI Codex agents developed
and formalised the argument.

In `[6 * 4^m, 8 * 4^m)`, at least two summands have width `m + 1`, so the
third determines the residue modulo `2^(m+1) + 1`. At most `2^m` residues
are possible, and each occurs at most `2^m` times.
-/

open scoped Classical

namespace BinarySquares

/-- A binary square is zero or two copies of a positive binary block of width `w`. -/
def IsSquare (n : ℕ) : Prop :=
  n = 0 ∨ ∃ w x : ℕ, 0 < w ∧ 2 ^ (w - 1) ≤ x ∧ x < 2 ^ w ∧ n = x * (2 ^ w + 1)

/-- The set of sums of three binary squares. -/
def Three : Set ℕ :=
  {n | ∃ a b c : ℕ, IsSquare a ∧ IsSquare b ∧ IsSquare c ∧ n = a + b + c}

/-- Repeat the canonical binary expansion of a natural number. -/
private def repeatBlock (x : ℕ) := x * (2 ^ (Nat.digits 2 x).length + 1)

/-- The width bounds in the definition give the canonical digit count. -/
private theorem isSquare_iff_repeat (n : ℕ) : IsSquare n ↔ ∃ x, n = repeatBlock x := by
  have hb : 1 < (2 : ℕ) := by decide
  constructor
  · rintro (rfl | ⟨w, x, hw, hlo, hhi, rfl⟩)
    · exact ⟨0, by simp [repeatBlock]⟩
    have h₁ := (Nat.lt_digits_length_iff hb x).2 hlo
    have h₂ := (Nat.digits_length_le_iff hb x).2 hhi
    have hlen : (Nat.digits 2 x).length = w := by omega
    exact ⟨x, by rw [repeatBlock, hlen]⟩
  · rintro ⟨x, rfl⟩
    by_cases hz : x = 0
    · exact Or.inl (by simp [hz, repeatBlock])
    let w := (Nat.digits 2 x).length
    have hw : 0 < w := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hz)
    refine Or.inr ⟨w, x, hw, ?_, (Nat.digits_length_le_iff hb x).1 le_rfl, rfl⟩
    exact (Nat.lt_digits_length_iff hb x).1 (show w - 1 < w by omega)

/-- Repetition commutes with taking the canonical digits, even at zero. -/
private theorem digits_repeatBlock (x : ℕ) :
    Nat.digits 2 (repeatBlock x) = Nat.digits 2 x ++ Nat.digits 2 x := by
  rw [Nat.digits_append_digits (by decide), repeatBlock, Nat.mul_add, Nat.mul_one,
    Nat.mul_comm x (2 ^ (Nat.digits 2 x).length), Nat.add_comm]

/-- Binary squares have two identical canonical binary blocks, including zero. -/
theorem isSquare_iff_digits (n : ℕ) :
    IsSquare n ↔ ∃ x : ℕ, Nat.digits 2 n = Nat.digits 2 x ++ Nat.digits 2 x := by
  simp_rw [isSquare_iff_repeat, ← digits_repeatBlock, Nat.digits_inj_iff]

private def modulus (m : ℕ) : ℕ := 2 ^ (m + 1) + 1

/-- Each shorter block is determined by its numerical value, with zero included. -/
private def shortResidues (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).image (fun x => repeatBlock x % modulus m)

/-- Squares below the cutoff are full width or shorter. -/
private theorem squareAtScale {m n : ℕ} (hn : IsSquare n) (h : n < 8 * 4^m) :
    n < 4 * 4^m ∧ (n < 4^m ∧ n % modulus m ∈ shortResidues m ∨ modulus m ∣ n) := by
  obtain ⟨x, rfl⟩ := (isSquare_iff_repeat n).mp hn
  let w := (Nat.digits 2 x).length
  have hb : 1 < (2 : ℕ) := by decide
  have hlen : (Nat.digits 2 (repeatBlock x)).length = w + w := by
    rw [digits_repeatBlock, List.length_append]
  have hp (k : ℕ) : (4 : ℕ)^k = 2^(k + k) := by rw [pow_add]; exact mul_pow 2 2 k
  have hw : w ≤ m + 1 := by
    have hlim : repeatBlock x < 2^(3 + (m + m)) := by rw [pow_add, ← hp m]; exact h
    have hbits := (Nat.digits_length_le_iff hb _).2 hlim
    omega
  have hs : repeatBlock x < 4^w := by
    rw [hp, ← Nat.digits_length_le_iff hb, hlen]
  refine ⟨?_, ?_⟩
  · rw [← pow_succ']
    exact hs.trans_le (Nat.pow_le_pow_right (by decide) hw)
  obtain hl | he := hw.lt_or_eq
  · have hlow : w ≤ m := by omega
    have hx := (Nat.digits_length_le_iff hb x).mp hlow
    exact Or.inl ⟨hs.trans_le (Nat.pow_le_pow_right (by decide) hlow),
      Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, rfl⟩⟩
  · right
    rw [repeatBlock, show (Nat.digits 2 x).length = m + 1 from he]
    exact dvd_mul_left _ _

/-- The two full-width summands contribute zero to the residue. -/
private theorem residue_mem {m n : ℕ} (hn : n ∈ Three)
    (hl : 6 * 4^m ≤ n) (hu : n < 8 * 4^m) : n % modulus m ∈ shortResidues m := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := hn
  obtain ⟨haBound, haWidth⟩ := squareAtScale ha (by omega : a < 8 * 4^m)
  obtain ⟨hbBound, hbWidth⟩ := squareAtScale hb (by omega : b < 8 * 4^m)
  obtain ⟨hcBound, hcWidth⟩ := squareAtScale hc (by omega : c < 8 * 4^m)
  have hdrop {x y z : ℕ} (hx : modulus m ∣ x) (hy : modulus m ∣ y) :
      (x + y + z) % modulus m = z % modulus m := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_add hx hy), zero_add, Nat.mod_mod]
  rcases haWidth with ⟨haSmall, haMod⟩ | haDvd <;>
    rcases hbWidth with ⟨hbSmall, hbMod⟩ | hbDvd <;>
    rcases hcWidth with ⟨hcSmall, hcMod⟩ | hcDvd
  all_goals try omega
  · rwa [show a + b + c = b + c + a by omega, hdrop hbDvd hcDvd]
  · rwa [show a + b + c = a + c + b by omega, hdrop haDvd hcDvd]
  · rwa [hdrop haDvd hbDvd]
  · rw [hdrop haDvd hbDvd, Nat.mod_eq_zero_of_dvd hcDvd]
    exact Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (Nat.pow_pos (by decide)), by simp [repeatBlock]⟩

/-- At least `4^m` integers in the indicated interval are missing from `Three`. -/
theorem slice (m : ℕ) :
    (4 : ℕ)^m ≤ ((Finset.Ico (6 * 4^m) (8 * 4^m)).filter (fun n => n ∉ Three)).card := by
  let I := Finset.Ico (6 * 4^m) (8 * 4^m)
  -- Only the quotient uses the offset from the left endpoint. The residue uses the sum.
  let f (n : ℕ) := ((n - 6 * 4^m) / modulus m, n % modulus m)
  have hconst : (2 : ℕ) * 4^m ≤ 2^m * modulus m := calc
    _ = (2 : ℕ)^m * 2^(m + 1) := by rw [pow_succ', mul_left_comm, ← mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hcount : (I.filter (fun n => n ∈ Three)).card ≤ (4 : ℕ)^m := by
    calc
      _ ≤ (Finset.range (2^m) ×ˢ shortResidues m).card := by
        apply Finset.card_le_card_of_injOn f
        · intro n hn
          obtain ⟨hI, hThree⟩ := Finset.mem_filter.mp hn
          obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hI
          refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, residue_mem hThree hl hu⟩
          exact (Nat.div_lt_iff_lt_mul (by simp [modulus])).mpr ((by omega :
            n - 6 * 4^m < 2 * 4^m).trans_le hconst)
        · intro x hx y hy hxy
          have hxL := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
          have hyL := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
          obtain ⟨hdiv, hmod⟩ := Prod.mk.inj hxy
          have heq := Nat.ext_div_modEq hdiv (Nat.ModEq.sub_right hxL hyL hmod)
          omega
      _ ≤ (4 : ℕ)^m := by
        rw [Finset.card_product, Finset.card_range, show (4 : ℕ) = 2 * 2 by decide, mul_pow]
        exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq (Finset.card_range _))
  have hpartition := Finset.card_filter_add_card_filter_not (s := I) (fun n => n ∈ Three)
  have hsize : I.card = 2 * 4^m := by simp [I]; omega
  change (4 : ℕ)^m ≤ (I.filter (fun n => n ∉ Three)).card
  omega

/-!
## From disjoint slices to an upper bound on the lower density

Add the omissions in the slices up to the cutoffs `2 * 4^m - 1`. The resulting bound
on the occupied proportion is `5/6` plus an error that vanishes along these cutoffs.
-/

private def cutoff (m : ℕ) : ℕ := 2 * 4 ^ m - 1

/-- The disjoint slices give at least `(4^m - 1) / 3` omissions up to `cutoff m`. -/
private theorem omissions (S : Set ℕ)
    (slice : ∀ m : ℕ, (4 : ℕ) ^ m ≤ ((Finset.Ico (6 * 4 ^ m) (8 * 4 ^ m)).filter
      (fun n => n ∉ S)).card) (m : ℕ) :
    4 ^ m ≤ 3 * ((Finset.Icc 1 (cutoff m)).filter (fun n => n ∉ S)).card + 1 := by
  induction m with
  | zero => simp [cutoff]
  | succ m ih =>
    let before := (Finset.Icc 1 (cutoff m)).filter (fun n => n ∉ S)
    let current := (Finset.Ico (6 * (4 : ℕ) ^ m) (8 * 4 ^ m)).filter (fun n => n ∉ S)
    have hdisjoint : Disjoint before current := by
      simp only [Finset.disjoint_left, before, current, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Ico, cutoff]
      intro n hn
      omega
    have hsubset : before ∪ current ⊆
        (Finset.Icc 1 (cutoff (m + 1))).filter (fun n => n ∉ S) := by
      intro n hn
      simp only [before, current, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_Ico, cutoff, pow_succ] at hn ⊢
      rcases hn with h | h <;> exact ⟨by omega, h.2⟩
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_union_of_disjoint hdisjoint] at hcard
    have hslice : 4 ^ m ≤ current.card := slice m
    change 4 ^ m ≤ 3 * before.card + 1 at ih
    rw [pow_succ]
    omega

/-- Omitting at least `4^m` integers in each indicated slice bounds the lower density. -/
theorem liminf_density_le_fiveSixths (S : Set ℕ)
    (slice : ∀ m : ℕ, (4 : ℕ) ^ m ≤ ((Finset.Ico (6 * 4 ^ m) (8 * 4 ^ m)).filter
      (fun n => n ∉ S)).card) :
    Filter.liminf (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) /
      (N : ℝ)) Filter.atTop ≤ (5 : ℝ) / 6 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.liminf_le_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / (6 * ε))
    let m := max N k
    have hmCutoff : m < cutoff m := by
      have hm : m < (4 : ℕ) ^ m := Nat.lt_pow_self (by decide)
      unfold cutoff
      omega
    have hkCutoff : (k : ℝ) ≤ (cutoff m : ℝ) := by
      exact_mod_cast (le_max_right N k).trans hmCutoff.le
    have herror : (1 : ℝ) < (cutoff m : ℝ) * (6 * ε) :=
      (div_lt_iff₀ (mul_pos (by norm_num) hε)).mp (hk.trans_le hkCutoff)
    have hpositive : (0 : ℝ) < (cutoff m : ℝ) := by
      exact_mod_cast (Nat.zero_le m).trans_lt hmCutoff
    have hcounts := (Finset.Icc 1 (cutoff m)).card_filter_add_card_filter_not (fun n => n ∈ S)
    rw [Nat.card_Icc] at hcounts
    have homit := omissions S slice m
    have hoccupiedReal :
        6 * (((Finset.Icc 1 (cutoff m)).filter (fun n => n ∈ S)).card : ℝ) ≤
          5 * (cutoff m : ℝ) + 1 := by
      norm_cast
      unfold cutoff at hcounts homit ⊢
      omega
    refine ⟨cutoff m, (le_max_left N k).trans hmCutoff.le, (div_le_iff₀ hpositive).2 ?_⟩
    linarith only [hoccupiedReal, herror]
  · exact Filter.isBoundedUnder_of
      ⟨0, fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

/-- The lower-density bound is strictly below nine tenths. -/
theorem liminf_density_lt_nineTenths (S : Set ℕ)
    (slice : ∀ m : ℕ, (4 : ℕ) ^ m ≤ ((Finset.Ico (6 * 4 ^ m) (8 * 4 ^ m)).filter
      (fun n => n ∉ S)).card) :
    Filter.liminf (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) /
      (N : ℝ)) Filter.atTop < (9 : ℝ) / 10 :=
  (liminf_density_le_fiveSixths S slice).trans_lt (by norm_num)

/-- Sums of three binary squares have lower asymptotic density at most five sixths. -/
theorem three_lowerDensity_le :
    Filter.liminf (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ Three)).card : ℝ) /
      (N : ℝ)) Filter.atTop ≤ (5 : ℝ) / 6 :=
  liminf_density_le_fiveSixths Three slice

/-- Conjecture 13 of Madhusudan, Nowotka, Rajasekaran and Shallit, MFCS 2018. -/
theorem mfcs_conjecture_13 :
    Filter.liminf (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ Three)).card : ℝ) /
      (N : ℝ)) Filter.atTop < (9 : ℝ) / 10 :=
  liminf_density_lt_nineTenths Three slice

end BinarySquares

#print axioms BinarySquares.slice
#print axioms BinarySquares.liminf_density_le_fiveSixths
#print axioms BinarySquares.liminf_density_lt_nineTenths
#print axioms BinarySquares.isSquare_iff_digits
#print axioms BinarySquares.three_lowerDensity_le
#print axioms BinarySquares.mfcs_conjecture_13
