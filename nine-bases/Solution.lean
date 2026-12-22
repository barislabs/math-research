/-
Released under the Apache License, Version 2.0.
Source: https://github.com/barislabs/math-research/tree/a92ab57ae5aa66cd5746835c7c2ce69e50880b37
Research directed by Baris Ari at BarisLabs. The original Lean proof was developed
with OpenAI Codex agents. See the cited release for its credits and provenance.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

/-!
# Repeated final digits of perfect squares

Borade and Mayle, *Square Curious Numbers*, §6, pp. 9–10, conjectured the nine bases.
Kiri8128 (9 September 2025) gave local tests and an interval argument for prime odd part.
See https://cs.uwaterloo.ca/journals/JIS/VOL24/Mayle/mayle3.pdf#page=10 and
https://kiri8128.hatenablog.com/entry/2025/09/09/225217 (especially footnote 4).

The question concerns nonzero repdigits of length `j` modulo `B ^ j`, where the square root
may vary with `j`. Multiplying by `(1 - B) ^ 2` gives a target independent of `j`. We lift
unit roots locally, then use the Chinese remainder theorem. A square `b ^ 2` coprime to
`B` in `(B, 2 * B)` gives the digit `b ^ 2 - B`. We check the small cases in the kernel.

For even bases from 6400 onwards we prove the interval bound directly.
If the base has at least nine distinct prime divisors, inclusion–exclusion gives a
coprime in a sufficiently long block of consecutive integers. The product of the
smallest primes bounds the size of that block relative to the square root.
For fewer prime divisors, a union bound counts the excluded odd integers directly.
-/

open Finset Function
open scoped BigOperators

namespace Repdigits

/-- The distinct prime factors of the base in increasing order, indexed from zero. -/
private def orderedPrime (B : ℕ) (i : Fin B.primeFactors.card) : ℕ :=
  B.primeFactors.orderEmbOfFin rfl i

/-- Every entry of the ordered list is prime. -/
private theorem orderedPrime_prime (B : ℕ) (i : Fin B.primeFactors.card) :
    (orderedPrime B i).Prime :=
  Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem _ _ _)

/-- The i-th prime factor is at least the i-th prime. -/
private theorem nthPrime_le_orderedPrime (B : ℕ) (i : Fin B.primeFactors.card) :
    Nat.nth Nat.Prime i ≤ orderedPrime B i := by
  let f (j : Fin B.primeFactors.card) := Nat.count Nat.Prime (orderedPrime B j)
  have hf : StrictMono f := fun j l h =>
    Nat.count_strict_mono (orderedPrime_prime B j)
      ((B.primeFactors.orderEmbOfFin rfl).strictMono h)
  rw [← Nat.nth_count (orderedPrime_prime B i)]
  apply Nat.nth_monotone Nat.infinite_setOfPred_prime
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    obtain ⟨_ | n, hn⟩ := i
    · exact Nat.zero_le _
    have h : (⟨n, by omega⟩ : Fin B.primeFactors.card) < ⟨n + 1, hn⟩ := Nat.lt_succ_self _
    exact (ih _ h).trans_lt (hf h)

/-- Taking the product in index order counts each prime factor once. -/
private theorem prod_orderedPrime {M : Type*} [CommMonoid M] (B : ℕ) (f : ℕ → M) :
    ∏ i : Fin B.primeFactors.card, f (orderedPrime B i) = ∏ p ∈ B.primeFactors, f p := by
  calc
    _ = ∏ p ∈ Finset.univ.map (B.primeFactors.orderEmbOfFin rfl).toEmbedding, f p :=
      (Finset.prod_map _ _ _).symm
    _ = _ := congrArg (fun S : Finset ℕ => ∏ p ∈ S, f p)
      (B.primeFactors.map_orderEmbOfFin_univ rfl)

/-- An integer avoiding every prime factor of a positive base is coprime to it. -/
private theorem coprime_of_avoids {B b : ℕ} (hB : B ≠ 0)
    (h : ∀ p ∈ B.primeFactors, ¬p ∣ b) : Nat.Coprime b B := by
  by_contra hb
  obtain ⟨p, hp, hpb, hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
  exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpB, hB⟩) hpb

/-- A fixed residue occurs within one of its expected count in a consecutive block. -/
private theorem blockCount_error (a n p r : ℕ) (hp : 0 < p) :
    |(#{x ∈ Ioc a (a + n) | x ≡ r [MOD p]} : ℚ) - (n : ℚ) / p| < 1 := by
  let l : ℚ := ((a : ℚ) - r) / p
  let u : ℚ := ((↑(a + n) : ℚ) - r) / p
  have hpu : 0 ≤ (n : ℚ) / p := by positivity
  have hun : u - l = (n : ℚ) / p := by
    dsimp [l, u]
    push_cast
    ring
  have hlu : l ≤ u := by linarith
  have hfloor : 0 ≤ ⌊u⌋ - ⌊l⌋ := sub_nonneg.mpr (Int.floor_mono hlu)
  have hcard : (#{x ∈ Ioc a (a + n) | x ≡ r [MOD p]} : ℚ) = (⌊u⌋ : ℚ) - ⌊l⌋ := by
    have H := Nat.Ioc_filter_modEq_card a (a + n) hp r
    change (↑(#{x ∈ Ioc a (a + n) | x ≡ r [MOD p]}) : ℤ) = max (⌊u⌋ - ⌊l⌋) 0 at H
    exact_mod_cast (H.trans (max_eq_left hfloor))
  rw [hcard, ← hun, abs_lt]
  constructor <;> linarith [Int.floor_le l, Int.lt_floor_add_one l,
    Int.floor_le u, Int.lt_floor_add_one u]

/-- The survival proportion is at least one over one more than the prime count. -/
private theorem density_lower (B : ℕ) :
    1 / (B.primeFactors.card + 1 : ℚ) ≤ ∏ p ∈ B.primeFactors, (1 - 1 / (p : ℚ)) := by
  rw [← prod_orderedPrime]
  calc
    1 / (B.primeFactors.card + 1 : ℚ) =
        ∏ i : Fin B.primeFactors.card, ((i : ℕ) + 1 : ℚ) / ((i : ℕ) + 2 : ℚ) := by
      rw [← Finset.prod_range (fun i => ((i : ℚ) + 1) / ((i : ℚ) + 2))]
      generalize B.primeFactors.card = k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.prod_range_succ, ← ih]
        push_cast
        rw [show (k : ℚ) + 1 + 1 = (k : ℚ) + 2 by ring]
        field_simp
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ <;> intro i hi
      · positivity
      have h := (Nat.add_two_le_nth_prime i).trans (nthPrime_le_orderedPrime B i)
      have h' : (i : ℕ) + (2 : ℚ) ≤ orderedPrime B i := by exact_mod_cast h
      rw [show ((i : ℕ) + 1 : ℚ) / ((i : ℕ) + 2 : ℚ) =
          1 - 1 / ((i : ℕ) + 2 : ℚ) by
        have : ((i : ℕ) + 2 : ℚ) ≠ 0 := by positivity
        field_simp
        ring]
      gcongr

/-- The sum of the inclusion–exclusion rounding errors is smaller than the expected count. -/
private theorem existsCoprimeInBlock {B : ℕ} (hB : B ≠ 0) (a : ℕ) :
    ∃ b ∈ Ioc a (a + (B.primeFactors.card + 1) * 2 ^ B.primeFactors.card),
      Nat.Coprime b B := by
  classical
  let S := B.primeFactors
  let n := (S.card + 1) * 2 ^ S.card
  let X := Ioc a (a + n)
  let F (p : ℕ) : Finset X := Finset.univ.filter (fun x => p ∣ x.val)
  have hc (T : Finset ℕ) (hT : T ⊆ S) :
      #(T.inf F) = #(X.filter (fun x => (∏ p ∈ T, p) ∣ x)) := by
    have hEq : T.inf F = X.attach.filter (fun x => (∏ p ∈ T, p) ∣ x.val) := by
      ext x
      simp only [Finset.mem_inf, F, mem_filter, mem_univ, true_and, mem_attach]
      refine ⟨Finset.prod_dvd_of_isRelPrime ?_, fun hd p hp =>
        (Finset.dvd_prod_of_mem _ hp).trans hd⟩
      intro p hp q hq hpq
      have prime (r : ℕ) (hr : r ∈ T) := Nat.prime_of_mem_primeFactors (hT hr)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr hpq)
    simp [hEq, Finset.filter_attach]
  by_contra! h
  have he : S.inf (fun p => (F p)ᶜ) = ∅ := by
    ext x
    simp only [Finset.mem_inf, Finset.mem_compl, F, mem_filter, mem_univ, true_and,
      notMem_empty, iff_false]
    exact fun hx => h x.val x.property (coprime_of_avoids hB hx)
  let c (T : Finset ℕ) : ℚ := #(T.inf F)
  have hz : ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * c T = 0 := by
    have hIE := Finset.inclusion_exclusion_card_inf_compl S F
    rw [he, card_empty, Nat.cast_zero] at hIE
    have H := congrArg (fun z : ℤ => (z : ℚ)) hIE.symm
    push_cast at H
    exact H
  let d (T : Finset ℕ) : ℚ := ∏ p ∈ T, (p : ℚ)
  have heach (T : Finset ℕ) (hT : T ∈ S.powerset) :
      (-1 : ℚ) ^ T.card * ((n : ℚ) / d T) < (-1 : ℚ) ^ T.card * c T + 1 := by
    have hsub := Finset.mem_powerset.mp hT
    have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (hsub hp)).pos
    have H := blockCount_error a n (∏ p ∈ T, p) 0 hpos
    simp only [Nat.modEq_zero_iff_dvd, Nat.cast_prod] at H
    change |(↑(#(X.filter (fun x => (∏ p ∈ T, p) ∣ x))) : ℚ) - ↑n / d T| < 1 at H
    rw [← hc T hsub] at H
    obtain ⟨hl, hu⟩ := abs_lt.mp H
    change -1 < c T - ↑n / d T at hl
    change c T - ↑n / d T < 1 at hu
    rcases Nat.even_or_odd T.card with hE | hO
    · rw [hE.neg_one_pow]
      linarith
    · rw [hO.neg_one_pow]
      linarith
  have hl := Finset.sum_lt_sum_of_nonempty (Finset.powerset_nonempty S) heach
  rw [Finset.sum_add_distrib, hz, Finset.sum_const, nsmul_eq_mul, mul_one, zero_add,
    Finset.card_powerset] at hl
  have hid : (n : ℚ) * (∏ p ∈ S, (1 - 1 / (p : ℚ))) =
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * ((n : ℚ) / d T) := by
    rw [Finset.prod_sub (fun _ => 1) (fun p : ℕ => 1 / (p : ℚ)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    simp [d, div_eq_mul_inv, Finset.prod_inv_distrib, mul_left_comm]
  rw [← hid, Nat.cast_pow, Nat.cast_ofNat] at hl
  have hd := mul_le_mul_of_nonneg_left (density_lower B) (show (0 : ℚ) ≤ n by positivity)
  change (n : ℚ) * (1 / (S.card + 1 : ℚ)) ≤ _ at hd
  have hn : (n : ℚ) * (1 / (S.card + 1 : ℚ)) = 2 ^ S.card := by
    dsimp [n]
    push_cast
    have hs : (S.card + 1 : ℚ) ≠ 0 := by positivity
    field_simp
  rw [hn] at hd
  exact (not_lt_of_ge hd) hl

/-- Use the first nine prime lower bounds, then retain the final bound of 23. -/
private def lowerPrime (i : ℕ) : ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23][i]?.getD 23

/-- Beyond the table the constant bound 23 suffices. -/
private theorem lowerPrime_eq_of_ge (i : ℕ) (hi : 9 ≤ i) : lowerPrime i = 23 := by
  unfold lowerPrime
  rw [List.getElem?_eq_none (by simpa using hi)]
  rfl

/-- The tabulated bounds are positive and no larger than the corresponding primes. -/
private theorem lowerPrime_bounds (i : ℕ) :
    0 < lowerPrime i ∧ lowerPrime i ≤ Nat.nth Nat.Prime i := by
  rw [← Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
  by_cases hi : i < 9
  · interval_cases i <;> decide
  · rw [lowerPrime_eq_of_ge i (by omega)]
    refine ⟨by decide, ?_⟩
    exact le_trans (by decide : Nat.count Nat.Prime 23 ≤ 9) (by omega)

/-- The product of the tabulated lower bounds is at most the base. -/
private theorem prod_lowerPrime_le (B : ℕ) (hB : 0 < B) :
    ∏ i ∈ range B.primeFactors.card, lowerPrime i ≤ B := by
  rw [Finset.prod_range]
  calc
    _ ≤ ∏ i : Fin B.primeFactors.card, orderedPrime B i :=
      Finset.prod_le_prod fun i _ =>
        (lowerPrime_bounds i).2.trans (nthPrime_le_orderedPrime B i)
    _ = ∏ p ∈ B.primeFactors, p := prod_orderedPrime B id
    _ ≤ B := Nat.le_of_dvd hB (Nat.prod_primeFactors_dvd B)

/-- Minimum integer square root needed to fit the inclusion–exclusion block. -/
private def largeWidth (k : ℕ) : ℕ := 5 * (k + 1) * 2 ^ (k - 1)

/-- For nine or more prime factors the product provides enough room. -/
private theorem largeWidth_sq_le (k : ℕ) (hk : 9 ≤ k) :
    largeWidth k ^ 2 ≤ ∏ i ∈ range k, lowerPrime i := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : largeWidth (k + 1) ≤ 3 * largeWidth k := by
      unfold largeWidth
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
      have h : 5 * (k + 1 + 1) * 2 ≤ 3 * (5 * (k + 1)) := by omega
      nlinarith only [Nat.mul_le_mul_right (2 ^ (k - 1)) h]
    calc
      _ ≤ (3 * largeWidth k) ^ 2 := Nat.pow_le_pow_left hstep _
      _ = 9 * largeWidth k ^ 2 := by ring
      _ ≤ (∏ i ∈ range k, lowerPrime i) * 23 := by omega
      _ = _ := by rw [Finset.prod_range_succ, lowerPrime_eq_of_ge _ hk]

/-- The interval above the integer square root lies inside the strict square bounds. -/
private theorem squareBounds {B d b : ℕ} (hB : 0 < B) (hd : 5 * d ≤ 2 * B.sqrt)
    (hl : B.sqrt < b) (hu : b ≤ B.sqrt + d) : B < b ^ 2 ∧ b ^ 2 < 2 * B := by
  refine ⟨Nat.sqrt_lt'.mp hl, ?_⟩
  have H := Nat.pow_le_pow_left (show 5 * b ≤ 7 * B.sqrt by omega) 2
  simp only [mul_pow] at H
  norm_num at H
  have := Nat.sqrt_le' B
  omega

/-- Use inclusion–exclusion for bases with at least nine distinct prime factors. -/
private theorem largeCase {B : ℕ} (hB : 0 < B) (hk : 9 ≤ B.primeFactors.card) :
    ∃ b : ℕ, Nat.Coprime b B ∧ B < b ^ 2 ∧ b ^ 2 < 2 * B := by
  let k := B.primeFactors.card
  let n := (k + 1) * 2 ^ k
  have hw : 5 * n = 2 * largeWidth k := by
    unfold n largeWidth
    rw [← pow_sub_one_mul (show k ≠ 0 by omega) (2 : ℕ)]
    ring
  have hW : largeWidth k ≤ B.sqrt :=
    Nat.le_sqrt'.mpr ((largeWidth_sq_le k hk).trans (prod_lowerPrime_le B hB))
  have hd : 5 * n ≤ 2 * B.sqrt := by omega
  obtain ⟨b, hb, hcopr⟩ := existsCoprimeInBlock hB.ne' B.sqrt
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hb
  exact ⟨b, hcopr, squareBounds hB hd hl hu⟩

/-- Every prime divisor occurs in the ordered list. -/
private theorem exists_orderedPrime {B p : ℕ} (hp : p ∈ B.primeFactors) :
    ∃ i, orderedPrime B i = p := by
  obtain ⟨i, hi⟩ := (B.primeFactors.orderIsoOfFin rfl).surjective ⟨p, hp⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- An even base has 2 as its first prime divisor. -/
private theorem orderedPrime_at_zero {B : ℕ} (h2 : 2 ∈ B.primeFactors)
    (i : Fin B.primeFactors.card) (hi : (i : ℕ) = 0) : orderedPrime B i = 2 := by
  obtain ⟨j, hj⟩ := exists_orderedPrime h2
  have hij : i ≤ j := by simp [Fin.le_iff_val_le_val, hi]
  have hle : orderedPrime B i ≤ orderedPrime B j :=
    (B.primeFactors.orderEmbOfFin rfl).monotone hij
  exact le_antisymm (hj ▸ hle) (orderedPrime_prime B i).two_le

/-- Upper bound on the number of odd candidates excluded by one prime. -/
private def budget (n i : ℕ) : ℕ := if i = 0 then 0 else n / lowerPrime i + 1

/-- Each odd prime rules out at most a whole quotient plus one odd position. -/
private theorem oddFilter_bound {B : ℕ} (h2 : 2 ∈ B.primeFactors)
    (a n : ℕ) (i : Fin B.primeFactors.card) :
    #{x ∈ Ioc a (a + n) | orderedPrime B i ∣ 2 * x + 1} ≤ budget n i := by
  unfold budget
  split_ifs with hi
  · rw [orderedPrime_at_zero h2 i hi]
    simp
  let p := orderedPrime B i
  let q := lowerPrime i
  have hqp : q ≤ p := (lowerPrime_bounds i).2.trans (nthPrime_le_orderedPrime B i)
  have hq : 0 < q := (lowerPrime_bounds i).1
  have hp := orderedPrime_prime B i
  have hp2 : p ≠ 2 := by
    have := (Nat.add_two_le_nth_prime i).trans (nthPrime_le_orderedPrime B i)
    unfold p
    omega
  let r := p / 2
  have hodd := hp.odd_of_ne_two hp2
  have hr : 2 * r + 1 = p := Nat.two_mul_div_two_add_one_of_odd hodd
  have hcopr : Nat.Coprime p 2 := hodd.coprime_two_right
  have hsub : {x ∈ Ioc a (a + n) | p ∣ 2 * x + 1} ⊆ {x ∈ Ioc a (a + n) | x ≡ r [MOD p]} := by
    intro x hx
    obtain ⟨hx, hdiv⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx, Nat.ModEq.cancel_left_of_coprime hcopr ?_⟩
    apply Nat.ModEq.add_right_cancel' 1
    rw [hr]
    exact hdiv.modEq_zero_nat.trans (Nat.modulus_modEq_zero).symm
  apply (Finset.card_le_card hsub).trans
  have H := (abs_lt.mp (blockCount_error a n p r hp.pos)).2
  have hle : (n : ℚ) / p ≤ (n : ℚ) / q := by gcongr
  have hn := Nat.lt_mul_div_succ n hq
  have hn' : (n : ℚ) / q < ↑(n / q) + 1 := by
    apply (div_lt_iff₀ (by exact_mod_cast hq)).mpr
    exact_mod_cast (show n < (n / q + 1) * q by simpa [mul_comm] using hn)
  have hlt : (#({x ∈ Ioc a (a + n) | x ≡ r [MOD p]}) : ℚ) < ↑(n / q + 2) := by
    push_cast
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

/-- The union bound leaves an odd position when the total budget is below the block size. -/
private theorem smallCase {B : ℕ} (hB : 0 < B) (h2 : 2 ∈ B.primeFactors)
    (n : ℕ) (hn : ∑ i ∈ range B.primeFactors.card, budget n i < n)
    (hroom : 5 * n ≤ B.sqrt) :
    ∃ b : ℕ, Nat.Coprime b B ∧ B < b ^ 2 ∧ b ^ 2 < 2 * B := by
  classical
  let a := (B.sqrt - 1) / 2
  let X := Ioc a (a + n)
  let F (i : Fin B.primeFactors.card) := X.filter (fun x => orderedPrime B i ∣ 2 * x + 1)
  have hx : ∃ x ∈ X, ∀ i, ¬orderedPrime B i ∣ 2 * x + 1 := by
    by_contra! h
    have hsub : X ⊆ Finset.univ.biUnion F := by
      intro x hx
      obtain ⟨i, hdiv⟩ := h x hx
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hdiv⟩⟩
    have H := calc
      n = #X := by simp [X, Nat.card_Ioc]
      _ ≤ #(Finset.univ.biUnion F) := Finset.card_le_card hsub
      _ ≤ ∑ i, #(F i) := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin B.primeFactors.card, budget n i :=
        Finset.sum_le_sum (fun i _ => oddFilter_bound h2 a n i)
      _ = ∑ i ∈ range B.primeFactors.card, budget n i :=
        (Finset.sum_range _).symm
    omega
  obtain ⟨x, hx, havoid⟩ := hx
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hx
  have hs : 0 < B.sqrt := Nat.sqrt_pos.mpr hB
  have hcop : Nat.Coprime (2 * x + 1) B := by
    apply coprime_of_avoids hB.ne'
    intro p hp
    obtain ⟨i, rfl⟩ := exists_orderedPrime hp
    exact havoid i
  refine ⟨2 * x + 1, hcop, squareBounds hB (d := 2 * n) (by omega) ?_ ?_⟩ <;>
    dsimp [a] at hl hu <;> omega

/-- Every even base of at least 6400 has a coprime square strictly between it and its double. -/
theorem existsCoprimeSquareInInterval {B : ℕ} (hB : 6400 ≤ B) (he : 2 ∣ B) :
    ∃ b : ℕ, Nat.Coprime b B ∧ B < b ^ 2 ∧ b ^ 2 < 2 * B := by
  have hpos : 0 < B := by omega
  let k := B.primeFactors.card
  by_cases hk : 9 ≤ k
  · exact largeCase hpos hk
  have h2 : 2 ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hpos.ne'⟩
  by_cases hk' : k ≤ 5
  · apply smallCase hpos h2 16
    · exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.range_mono hk'))
        (by decide : ∑ i ∈ range 5, budget 16 i < 16)
    · exact Nat.le_sqrt'.mpr (by omega)
  have checkedCase (m n : ℕ) (hm : k = m) (hcount : ∑ i ∈ range m, budget n i < n)
      (hsize : (5 * n) ^ 2 ≤ ∏ i ∈ range m, lowerPrime i) :
      ∃ b : ℕ, Nat.Coprime b B ∧ B < b ^ 2 ∧ b ^ 2 < 2 * B := by
    subst m
    exact smallCase hpos h2 n hcount (Nat.le_sqrt'.mpr (hsize.trans (prod_lowerPrime_le B hpos)))
  rcases (show k = 6 ∨ k = 7 ∨ k = 8 by omega) with hk6 | hk7 | hk8
  · exact checkedCase 6 33 hk6 (by decide) (by decide)
  · exact checkedCase 7 64 hk7 (by decide) (by decide)
  · exact checkedCase 8 170 hk8 (by decide) (by decide)

/-! ## Local square roots and the finite obstruction list -/

/-- The length-`j` repunit in base `B`, interpreted in the integers. -/
def repunit (B j : ℕ) : ℤ := ∑ i ∈ Finset.range j, (B : ℤ) ^ i

/-- A square modulo a positive integer modulus. -/
def SquareMod (m : ℕ) (D : ℤ) : Prop := ∃ x : ℤ, x ^ 2 ≡ D [ZMOD (m : ℤ)]

/-- The local residue that determines whether a repeated digit can end a square. -/
def target (B a : ℕ) : ℤ := (a : ℤ) * (1 - (B : ℤ))

/-- Squareness of the repdigit is equivalent to squareness of the fixed local target. -/
theorem squareMod_repdigit (B a j : ℕ) :
    SquareMod (B ^ j) ((a : ℤ) * repunit B j) ↔ SquareMod (B ^ j) (target B a) := by
  have hgeom : repunit B j * (1 - (B : ℤ)) = 1 - (B : ℤ) ^ j :=
    geom_sum_mul_neg (B : ℤ) j
  have hpow : (B : ℤ) ^ j ≡ 0 [ZMOD ((B ^ j : ℕ) : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd, Nat.cast_pow]
  have hunit : repunit B j * (1 - (B : ℤ)) ≡ 1 [ZMOD ((B ^ j : ℕ) : ℤ)] := by
    rw [hgeom]
    exact (sub_zero (1 : ℤ)) ▸ hpow.sub_left 1
  have swap (u v : ℤ) (hu : u * v ≡ 1 [ZMOD ((B ^ j : ℕ) : ℤ)]) :
      SquareMod (B ^ j) ((a : ℤ) * u) → SquareMod (B ^ j) ((a : ℤ) * v) := by
    rintro ⟨x, hx⟩
    refine ⟨x * v, ?_⟩
    rw [mul_pow]
    apply (hx.mul_right _).trans
    rw [show (a : ℤ) * u * v ^ 2 = (a : ℤ) * v * (u * v) by ring]
    simpa using hu.mul_left ((a : ℤ) * v)
  exact ⟨swap _ _ hunit, swap _ _ (by rw [mul_comm]; exact hunit)⟩

/-- Square roots reduce along divisibility of moduli. -/
theorem SquareMod.of_dvd {m n : ℕ} {D : ℤ} (hmn : m ∣ n) (h : SquareMod n D) :
    SquareMod m D := by
  let ⟨x, hx⟩ := h
  exact ⟨x, hx.of_dvd (by exact_mod_cast hmn)⟩

/-- An odd square is 1 modulo 8, since one of two consecutive integers is even. -/
private theorem odd_square_mod_eight {b : ℤ} (h : b ≡ 1 [ZMOD (2 : ℤ)]) :
    b ^ 2 ≡ 1 [ZMOD (8 : ℤ)] := by
  obtain ⟨k, rfl⟩ := (Int.odd_iff.mpr (show b % 2 = 1 from h)).exists_bit1
  obtain ⟨u, hu⟩ := Int.two_dvd_mul_add_one k
  exact Int.modEq_iff_dvd.mpr ⟨-u, by linear_combination -4 * hu⟩

/-- An odd root at precision r admits a correction by a multiple of 2^(r−1). -/
private theorem lift_two (D : ℤ) (hD : D ≡ 1 [ZMOD (8 : ℤ)]) (e : ℕ) :
    SquareMod (2 ^ e) D := by
  suffices lift : ∀ i : ℕ, ∃ x : ℤ, x ≡ 1 [ZMOD (2 : ℤ)] ∧
      x ^ 2 ≡ D [ZMOD (2 : ℤ) ^ (i + 3)] by
    obtain ⟨x, _, hx⟩ := lift e
    exact ⟨x, mod_cast hx.of_dvd (pow_dvd_pow (2 : ℤ) (by omega : e ≤ e + 3))⟩
  intro i
  induction i with
  | zero => exact ⟨1, .rfl, by simpa using hD.symm⟩
  | succ i ih =>
    obtain ⟨x, hodd, hx⟩ := ih
    obtain ⟨q, hq⟩ := hx.symm.dvd
    have hEven : (2 : ℤ) ∣ 1 + x :=
      Int.modEq_zero_iff_dvd.mp ((hodd.add_left 1).trans (by decide))
    obtain ⟨u, hu⟩ := hEven.mul_left q
    rw [mul_add, mul_one] at hu
    let y := x + q * (2 : ℤ) ^ (i + 2)
    refine ⟨y, ?_, ?_⟩
    · have hdiv : (2 : ℤ) ∣ (2 : ℤ) ^ (i + 2) := dvd_pow_self _ (by omega)
      have he : q * (2 : ℤ) ^ (i + 2) ≡ 0 [ZMOD (2 : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (hdiv.mul_left q)
      simpa [y] using hodd.add he
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨-(u + q ^ 2 * (2 : ℤ) ^ i), ?_⟩
      dsimp [y]
      rw [show i + 1 + 3 = i + 4 by omega]
      simp only [pow_add] at hq ⊢
      norm_num at hq ⊢
      linear_combination -hq - 8 * (2 : ℤ) ^ i * hu

/-- A unit root at an odd prime has invertible derivative and lifts to all powers. -/
private theorem lift_odd {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) {D x : ℤ}
    (hx : x ^ 2 ≡ D [ZMOD (p : ℤ)]) (hxUnit : ¬ (p : ℤ) ∣ x) (e : ℕ) :
    SquareMod (p ^ e) D := by
  have : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).substr hp₂)
  suffices lift : ∀ i : ℕ, ∃ y : ℤ, ¬ (p : ℤ) ∣ y ∧
      y ^ 2 ≡ D [ZMOD (p : ℤ) ^ (i + 1)] by
    obtain ⟨y, _, hy⟩ := lift e
    exact ⟨y, mod_cast hy.of_dvd (pow_dvd_pow (p : ℤ) (by omega : e ≤ e + 1))⟩
  intro i
  induction i with
  | zero => exact ⟨x, hxUnit, by simpa using hx⟩
  | succ i ih =>
    obtain ⟨y, hunit, hy⟩ := ih
    obtain ⟨q, hq⟩ := hy.symm.dvd
    have hy' : (y : ZMod p) ≠ 0 := fun h =>
      hunit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective (-(q : ZMod p) / (2 * (y : ZMod p)))
    have hcorrection : ((q + 2 * y * t : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ht, mul_div_cancel₀ _ (mul_ne_zero htwo hy')]
      ring
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcorrection
    let m : ℤ := (p : ℤ) ^ (i + 1)
    have hw : m = (p : ℤ) * (p : ℤ) ^ i := pow_succ' _ _
    refine ⟨y + t * m, ?_, ?_⟩
    · intro hd
      apply hunit
      have he : (p : ℤ) ∣ t * m := (dvd_pow_self _ (by omega : i + 1 ≠ 0)).mul_left t
      simpa using dvd_sub hd he
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨-(u + t ^ 2 * (p : ℤ) ^ i), ?_⟩
      rw [pow_succ (p : ℤ) (i + 1)]
      change D - (y + t * m) ^ 2 = m * p * -(u + t ^ 2 * (p : ℤ) ^ i)
      change y ^ 2 - D = m * q at hq
      linear_combination -hq - m * hu - t ^ 2 * m * hw

/-- Combine roots for the exact prime powers in the factorisation of the modulus. -/
private theorem squareMod_of_prime_powers {n : ℕ} (hn : n ≠ 0) {D : ℤ}
    (h : ∀ p ∈ n.primeFactors, SquareMod (p ^ n.factorization p) D) : SquareMod n D := by
  classical
  let m (p : ℕ) := p ^ n.factorization p
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < m p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  let x (p : ℕ) : ℤ := if hp : p ∈ n.primeFactors then Classical.choose (h p hp) else 0
  let r (p : ℕ) : ℕ := (x p % (m p : ℤ)).toNat
  have hpair : Set.Pairwise (↑n.primeFactors : Set ℕ) (Nat.Coprime on m) := by
    intro p hp q hq hpq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq
  let c := Nat.chineseRemainderOfFinset r m n.primeFactors (fun p hp => (hpos p hp).ne') hpair
  have hcong (p : ℕ) (hp : p ∈ n.primeFactors) :
      (c.val : ℤ) ^ 2 ≡ D [ZMOD (m p : ℤ)] := by
    have hcrt := Int.natCast_modEq_iff.mpr (c.property p hp)
    have hr : (r p : ℤ) = x p % (m p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hpos p hp).ne'))
    rw [hr] at hcrt
    have hx : x p ^ 2 ≡ D [ZMOD (m p : ℤ)] := by
      simpa only [x, dite_eq_left hp, m] using Classical.choose_spec (h p hp)
    exact ((hcrt.trans (Int.mod_modEq _ _)).pow 2).trans hx
  refine ⟨c.val, Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr ?_)⟩
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  exact Finset.prod_dvd_of_isRelPrime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp (hpair hp hq hpq))
    (fun p hp => Int.natCast_dvd.mp (hcong p hp).dvd)

/-- The unit square criteria at primes dividing the base. -/
structure LocalDigit (B a : ℕ) : Prop where
  two : 2 ∣ B → target B a ≡ 1 [ZMOD (8 : ℤ)]
  odd : ∀ p : ℕ, p.Prime → p ∣ B → p ≠ 2 → ∃ x : ℤ,
    ¬ (p : ℤ) ∣ x ∧ x ^ 2 ≡ target B a [ZMOD (p : ℤ)]

/-- A digit satisfying the local prime conditions works at every length. -/
theorem LocalDigit.squareMod {B a : ℕ} (h : LocalDigit B a) (hB : B ≠ 0) (j : ℕ) :
    SquareMod (B ^ j) ((a : ℤ) * repunit B j) := by
  apply (squareMod_repdigit B a j).mpr
  apply squareMod_of_prime_powers (pow_ne_zero _ hB)
  intro p hp
  have hp₁ := Nat.prime_of_mem_primeFactors hp
  have hpB : p ∣ B := hp₁.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  by_cases hp₂ : p = 2
  · subst p
    exact lift_two (target B a) (h.two hpB) _
  · obtain ⟨x, hxu, hx⟩ := h.odd p hp₁ hpB hp₂
    exact lift_odd hp₁ hp₂ hx hxu _

/-- Digit 1 suffices for odd bases and multiples of eight. -/
private theorem local_one {B : ℕ} (hB : ¬ 2 ∣ B ∨ 8 ∣ B) : LocalDigit B 1 := by
  constructor
  · intro h₂
    have h₈ := hB.resolve_left (fun hn => hn h₂)
    have h : (B : ℤ) ≡ 0 [ZMOD (8 : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h₈)
    simpa [target] using h.sub_left 1
  · intro p hp hpB _
    have h : (B : ℤ) ≡ 0 [ZMOD (p : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hpB)
    refine ⟨1, ?_, ?_⟩
    · exact_mod_cast (Nat.dvd_one.not.mpr hp.ne_one)
    · simpa [target] using (h.sub_left 1).symm

/-- A coprime square strictly above the base gives a local residue. -/
private theorem local_of_coprime_square {B b : ℕ} (hc : Nat.Coprime b B) (hlo : B < b ^ 2) :
    LocalDigit B (b ^ 2 - B) := by
  have htarget : target B (b ^ 2 - B) = ((b : ℤ) ^ 2 - (B : ℤ)) * (1 - (B : ℤ)) := by
    rw [target, Nat.cast_sub hlo.le, Nat.cast_pow]
  constructor
  · intro h₂
    have hb : (b : ℤ) ≡ 1 [ZMOD (2 : ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.odd_iff.mp (hc.of_dvd_right h₂).odd_of_right)
    have hB₂ : (B : ℤ) ≡ 0 [ZMOD (2 : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h₂)
    have hu : 1 - (B : ℤ) ≡ 1 [ZMOD (2 : ℤ)] := by simpa using hB₂.sub_left 1
    rw [htarget]
    refine (((odd_square_mod_eight hb).sub_right (B : ℤ)).mul_right (1 - (B : ℤ))).trans ?_
    simpa only [pow_two] using odd_square_mod_eight hu
  · intro p hp hpB _
    have hnd := hp.coprime_iff_not_dvd.mp (hc.of_dvd_right hpB).symm
    have hBmod : (B : ℤ) ≡ 0 [ZMOD (p : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hpB)
    refine ⟨b, by exact_mod_cast hnd, ?_⟩
    rw [htarget]
    simpa using (((Int.ModEq.refl ((b : ℤ) ^ 2)).sub hBmod).mul (hBmod.sub_left 1)).symm

/-- The nine bases for which repdigits eventually fail to be square residues. -/
def exceptional : Finset ℕ := {2, 4, 6, 10, 12, 20, 28, 42, 60}

/-- The four extra bases missed by the small interval search. -/
private def alternate : Finset ℕ := {54, 66, 130, 170}

/-- Explicit unit digits for those four bases. -/
private def alternateDigit : ℕ → ℕ
  | 54 => 19
  | 66 => 31
  | 130 => 79
  | 170 => 111
  | _ => 0

/-- The extra digits have unit roots at all odd primes and pass the test at 2. -/
private theorem alternateCert : ∀ B : Fin 171, B.val ∈ alternate →
    0 < alternateDigit B.val ∧ alternateDigit B.val < B.val ∧
    target B.val (alternateDigit B.val) ≡ 1 [ZMOD (8 : ℤ)] ∧
    ∀ p : Fin (B.val + 1), p.val.Prime → p.val ∣ B.val → p.val ≠ 2 →
      ∃ x : Fin p.val, 0 < x.val ∧
        (x.val : ℤ) ^ 2 ≡ target B.val (alternateDigit B.val) [ZMOD (p.val : ℤ)] := by
  decide +kernel

/-- Convert finite root witnesses to local digits. -/
private theorem alternateWorks {B : ℕ} (hB : 2 ≤ B) (h : B ∈ alternate) :
    ∃ a : ℕ, 0 < a ∧ a < B ∧ LocalDigit B a := by
  have hlt : B < 171 := by simp [alternate] at h; omega
  obtain ⟨ha, haB, htwo, hodd⟩ := alternateCert ⟨B, hlt⟩ h
  refine ⟨alternateDigit B, ha, haB, ⟨fun _ => htwo, ?_⟩⟩
  intro p hp hpB hp₂
  have hle : p ≤ B := Nat.le_of_dvd (by omega) hpB
  obtain ⟨x, hx, hr⟩ := hodd ⟨p, Nat.lt_succ_of_le hle⟩ hp hpB hp₂
  refine ⟨x.val, ?_, hr⟩
  have hnd : ¬ p ∣ x.val := fun hd => (not_lt_of_ge (Nat.le_of_dvd hx hd)) x.isLt
  exact_mod_cast hnd

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Check the open interval directly for the remaining small even bases. -/
private theorem intervalCert : ∀ B : Fin 6400, 2 ≤ B.val → 2 ∣ B.val → ¬ 8 ∣ B.val →
    B.val ∉ exceptional → B.val ∉ alternate →
    ∃ i : Fin (Nat.sqrt (2 * B.val - 1) - Nat.sqrt B.val),
      let b := i.val + Nat.sqrt B.val + 1
      Nat.Coprime b B.val ∧ B.val < b ^ 2 ∧ b ^ 2 < 2 * B.val := by
  decide +kernel

/-- For each exceptional base, give a threshold and a list of obstructing moduli. -/
private def obstruction : ℕ → ℕ × List ℕ
  | 2 => (2, [4])
  | 4 => (2, [8])
  | 6 => (4, [16, 9])
  | 10 => (4, [16, 5])
  | 12 => (3, [32, 3])
  | 20 => (4, [128, 25])
  | 28 => (4, [128, 49])
  | 42 => (6, [64, 9, 49])
  | 60 => (4, [128, 25, 9])
  | _ => (0, [])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- Every nonzero digit fails at one of the listed divisors of the threshold power. -/
private theorem obstructionCert : ∀ B : Fin 61, B.val ∈ exceptional →
    let c := obstruction B.val
    1 ≤ c.1 ∧ ∀ a : Fin B.val, 0 < a.val → ∃ i : Fin c.2.length,
      let m := c.2[i.val]
      0 < m ∧ m ∣ B.val ^ c.1 ∧ ∀ x : Fin m,
        ¬ (x.val : ℤ) ^ 2 ≡ target B.val a.val [ZMOD (m : ℤ)] := by
  decide +kernel

/-- From some length onwards, every length-`j` nonzero repdigit is a nonsquare residue. -/
def EventuallyNoRepdigits (B : ℕ) : Prop := ∃ J : ℕ, 1 ≤ J ∧
  ∀ j : ℕ, J ≤ j → ∀ a : ℕ, 0 < a → a < B → ¬ SquareMod (B ^ j) ((a : ℤ) * repunit B j)

/-- Each listed base has an obstruction at a fixed length that holds at all later lengths. -/
theorem exceptional_no_repdigits {B : ℕ} (h : B ∈ exceptional) : EventuallyNoRepdigits B := by
  have hlt : B < 61 := by simp [exceptional] at h; omega
  have cert := obstructionCert ⟨B, hlt⟩ h
  refine ⟨(obstruction B).1, cert.1, ?_⟩
  intro j hj a ha haB hs
  obtain ⟨i, hm, hd, hn⟩ := cert.2 ⟨a, haB⟩ ha
  let m := (obstruction B).2[i.val]
  obtain ⟨x, hx⟩ := ((squareMod_repdigit B a j).mp hs).of_dvd
    (hd.trans (Nat.pow_dvd_pow B hj))
  have hrnonneg := Int.emod_nonneg x (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0)
  have hrlt := Int.emod_lt_of_pos x (by exact_mod_cast hm : 0 < (m : ℤ))
  let r : Fin m := ⟨(x % m).toNat, by omega⟩
  have hr : (r.val : ℤ) = x % m := Int.toNat_of_nonneg hrnonneg
  apply hn r
  rw [hr]
  exact ((Int.mod_modEq _ _).pow 2).trans hx

/-- All other bases admit one fixed digit, given the unbounded coprime-interval lemma. -/
theorem nonexceptional_repdigits
    (interval : ∀ B : ℕ, 6400 ≤ B → 2 ∣ B →
      ∃ b : ℕ, Nat.Coprime b B ∧ B < b ^ 2 ∧ b ^ 2 < 2 * B)
    {B : ℕ} (hB : 2 ≤ B) (h : B ∉ exceptional) :
    ∃ a : ℕ, 0 < a ∧ a < B ∧ ∀ j : ℕ, SquareMod (B ^ j) ((a : ℤ) * repunit B j) := by
  suffices ∃ a : ℕ, 0 < a ∧ a < B ∧ LocalDigit B a by
    obtain ⟨a, ha, haB, hl⟩ := this
    exact ⟨a, ha, haB, hl.squareMod (by omega)⟩
  by_cases h₂ : 2 ∣ B
  · by_cases h₈ : 8 ∣ B
    · exact ⟨1, by decide, by omega, local_one (.inr h₈)⟩
    by_cases hAlt : B ∈ alternate
    · exact alternateWorks hB hAlt
    have hb : ∃ b : ℕ, Nat.Coprime b B ∧ B < b ^ 2 ∧ b ^ 2 < 2 * B := by
      by_cases hBig : 6400 ≤ B
      · exact interval B hBig h₂
      · obtain ⟨i, hi⟩ := intervalCert ⟨B, by omega⟩ hB h₂ h₈ h hAlt
        exact ⟨i.val + Nat.sqrt B + 1, hi⟩
    obtain ⟨b, hc, hlo, hhi⟩ := hb
    exact ⟨b ^ 2 - B, by omega, by omega, local_of_coprime_square hc hlo⟩
  · exact ⟨1, by decide, by omega, local_one (.inl h₂)⟩

/-- The exact classification, conditional on the coprime-interval lemma. -/
theorem classification_of_interval
    (interval : ∀ B : ℕ, 6400 ≤ B → 2 ∣ B →
      ∃ b : ℕ, Nat.Coprime b B ∧ B < b ^ 2 ∧ b ^ 2 < 2 * B)
    {B : ℕ} (hB : 2 ≤ B) : EventuallyNoRepdigits B ↔ B ∈ exceptional := by
  refine ⟨?_, exceptional_no_repdigits⟩
  intro h
  by_contra hn
  obtain ⟨a, ha, haB, hs⟩ := nonexceptional_repdigits interval hB hn
  obtain ⟨J, _, hJ⟩ := h
  exact hJ J le_rfl a ha haB (hs J)

/-- The Borade–Mayle classification of the bases with a bound on square repdigit suffixes. -/
theorem classification {B : ℕ} (hB : 2 ≤ B) : EventuallyNoRepdigits B ↔ B ∈ exceptional :=
  classification_of_interval (fun _ hBig hEven => existsCoprimeSquareInInterval hBig hEven) hB

#print axioms classification

end Repdigits
