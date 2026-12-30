/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.OddQuotient

/-! # Recovery of the power of the characteristic from a polynomial -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

variable {p e d : ℕ} {P Q : ℚ[X]}

/-- A nonzero coefficient below p detects the exact substitution exponent. -/
theorem exponent_le_of_expand (hp : 1 < p) (he : expand ℚ (p ^ e) P = expand ℚ (p ^ d) Q)
    {i : ℕ} (hi : 0 < i) (hlt : i < p) (hc : P.coeff i ≠ 0) : d ≤ e := by
  by_contra! h
  have hd : p ^ d ∣ p ^ e * i := by
    by_contra hn
    apply hc
    rw [← coeff_expand_mul' (pow_pos (by omega : 0 < p) e), he,
      coeff_expand (pow_pos (by omega : 0 < p) d), ite_eq_right hn]
  have hs := dvd_trans (pow_dvd_pow p (show e + 1 ≤ d from h)) hd
  rw [pow_succ] at hs
  exact hlt.not_ge (Nat.le_of_dvd hi (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega) e) hs))

theorem recover_power (hp : 1 < p) (he : expand ℚ (p ^ e) P = expand ℚ (p ^ d) Q)
    (hP : ∃ i, 0 < i ∧ i < p ∧ P.coeff i ≠ 0)
    (hQ : ∃ i, 0 < i ∧ i < p ∧ Q.coeff i ≠ 0) : e = d ∧ P = Q := by
  obtain ⟨i, hi, ih, ci⟩ := hP
  obtain ⟨j, hj, jh, cj⟩ := hQ
  have h := le_antisymm (exponent_le_of_expand hp he.symm hj jh cj)
    (exponent_le_of_expand hp he hi ih ci)
  subst d
  exact ⟨rfl, expand_injective (pow_pos (by omega : 0 < p) e) he⟩

theorem coeff_product_nonneg (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) :
    0 ≤ (P * Q).coeff i := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hP _) (hQ _)

theorem coeff_product_pos (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ i, 0 ≤ Q.coeff i)
    {i : ℕ} (hi : 0 < P.coeff i) (hq : 0 < Q.coeff 0) : 0 < (P * Q).coeff i := by
  rw [coeff_mul]
  exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (hP _) (hQ _))
    ⟨(i, 0), by simp, mul_pos hi hq⟩

theorem multiset_positive {S : Multiset ℚ[X]} (h : ∀ P ∈ S, (∀ i, 0 ≤ P.coeff i) ∧
    0 < P.coeff 0) : (∀ i, 0 ≤ S.prod.coeff i) ∧ 0 < S.prod.coeff 0 := by
  induction S using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero, coeff_one]
    constructor
    · intro i
      split <;> norm_num
    · simp
  | @cons a S ih =>
    obtain ⟨ha, h0⟩ := h a (by simp)
    obtain ⟨hs, hs0⟩ := ih (fun P hm ↦ h P (Multiset.mem_cons_of_mem hm))
    rw [Multiset.prod_cons, mul_coeff_zero]
    exact ⟨coeff_product_nonneg ha hs, mul_pos h0 hs0⟩

/-- The coefficient and degree conditions used in the recovery argument. -/
structure IsDeltaFactor (p : ℕ) (P : ℚ[X]) : Prop where
  nonneg : ∀ i, 0 ≤ P.coeff i
  normalized : P.eval 1 = 1
  positive : 0 < P.natDegree
  small : P.natDegree < p
  oriented : P.leadingCoeff < P.coeff 0
  irreducible : Irreducible P

theorem IsDeltaFactor.leading_pos (h : IsDeltaFactor p P) : 0 < P.leadingCoeff :=
  lt_of_le_of_ne (h.nonneg P.natDegree) (leadingCoeff_ne_zero.mpr h.irreducible.ne_zero).symm

theorem IsDeltaFactor.constant_pos (h : IsDeltaFactor p P) : 0 < P.coeff 0 :=
  h.leading_pos.trans h.oriented

variable {S T : Multiset ℚ[X]}

theorem factor_witness (h : ∀ P ∈ S, IsDeltaFactor p P) (hne : S ≠ 0) :
    ∃ i, 0 < i ∧ i < p ∧ S.prod.coeff i ≠ 0 := by
  induction S using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | @cons a s _ =>
    have ha := h a (Multiset.mem_cons_self _ _)
    obtain ⟨hn, hc⟩ := multiset_positive (S := s) fun F hm ↦ by
      have hf := h F (Multiset.mem_cons_of_mem hm)
      exact ⟨hf.nonneg, hf.constant_pos⟩
    rw [Multiset.prod_cons]
    exact ⟨_, ha.positive, ha.small, (coeff_product_pos ha.nonneg hn
      (i := a.natDegree) ha.leading_pos hc).ne'⟩

theorem factor_empty (h : ∀ P ∈ S, IsDeltaFactor p P) :
    S.prod = 1 ↔ S = 0 := by
  refine ⟨fun he ↦ ?_, fun he ↦ by simp [he]⟩
  by_contra hn
  obtain ⟨i, hi, _, hc⟩ := factor_witness h hn
  exact hc (by rw [he, coeff_one, ite_eq_right hi.ne'])

theorem factors_recover_power (hp : 1 < p)
    (h : ∀ P ∈ S, IsDeltaFactor p P) (h' : ∀ P ∈ T, IsDeltaFactor p P)
    (he : expand ℚ (p ^ e) S.prod = expand ℚ (p ^ d) T.prod) :
    S.prod = T.prod ∧ (S ≠ 0 → e = d) := by
  have empty : S = 0 ↔ T = 0 := by
    rw [← factor_empty h, ← factor_empty h',
      ← expand_inj (pow_pos (by omega : 0 < p) e), map_one, he,
      ← expand_inj (pow_pos (by omega : 0 < p) d) (f := T.prod) (g := 1), map_one]
  by_cases hs : S = 0
  · simp [hs, empty.mp hs]
  have H := recover_power hp he (factor_witness h hs) (factor_witness h' (mt empty.mpr hs))
  exact ⟨H.2, fun _ ↦ H.1⟩

end Ramification
