/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.RecoverPower
public import Mathlib.Algebra.BigOperators.Associated

/-! # Separating a polynomial from its reciprocal -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

variable {p e d : ℕ} {P Q : ℚ[X]}

theorem reverse_twice (hP : P.coeff 0 ≠ 0) : P.reverse.reverse = P := by
  change reflect P.reverse.natDegree P.reverse = P
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hP), Nat.sub_zero]
  exact reflect_reflect

theorem eval_one_reverse (P : ℚ[X]) : P.reverse.eval 1 = P.eval 1 := by
  let _ := invertibleOfNonzero (one_ne_zero : (1 : ℚ) ≠ 0)
  have h := eval₂_reverse_mul_pow (RingHom.id ℚ) (1 : ℚ) P
  simpa using h

theorem IsDeltaFactor.reverse_nonunit (h : IsDeltaFactor p P) : ¬ IsUnit P.reverse := by
  intro hu
  obtain ⟨a, _, he⟩ := Polynomial.isUnit_iff.mp hu
  have hh := congrArg reverse he
  rw [reverse_C, reverse_twice h.constant_pos.ne'] at hh
  have hd := h.positive
  rw [← hh, natDegree_C] at hd
  omega

theorem IsDeltaFactor.coprime (h : IsDeltaFactor p P) (k : IsDeltaFactor p Q) :
    IsCoprime P Q.reverse := by
  apply h.irreducible.coprime_iff_not_dvd.mpr
  rintro ⟨a, ha⟩
  have he := congrArg reverse ha
  rw [reverse_twice k.constant_pos.ne', reverse_mul_of_domain] at he
  have hv := (k.irreducible.dvd_iff.mp (show P.reverse ∣ Q from ⟨_, he⟩)).resolve_left
    h.reverse_nonunit
  have eq := normalized_associated one_ne_zero ((eval_one_reverse P).trans h.normalized)
    k.normalized hv.symm
  have ho := k.oriented
  rw [← eq, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero h.constant_pos.ne',
    coeff_zero_reverse] at ho
  exact ho.not_ge h.oriented.le

variable {S T : Multiset ℚ[X]}

theorem factor_prod_coprime (h : ∀ P ∈ S, IsDeltaFactor p P)
    (k : ∀ Q ∈ T, IsDeltaFactor p Q) : IsCoprime S.prod T.prod.reverse := by
  induction S using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero]; exact isCoprime_one_left
  | @cons a s ih =>
    rw [Multiset.prod_cons]
    refine IsCoprime.mul_left ?_ (ih (fun _ hm ↦ h _ (Multiset.mem_cons_of_mem hm)))
    have ha := h a (Multiset.mem_cons_self _ _)
    clear ih
    induction T using Multiset.induction_on with
    | empty =>
      rw [Multiset.prod_zero, show (1 : ℚ[X]) = C 1 from (map_one C).symm, reverse_C, map_one]
      exact isCoprime_one_right
    | @cons b t iht =>
      rw [Multiset.prod_cons, reverse_mul_of_domain]
      exact (ha.coprime (k b (Multiset.mem_cons_self _ _))).mul_right
        (iht (fun _ hm ↦ k _ (Multiset.mem_cons_of_mem hm)))

theorem factor_prod_one (h : ∀ P ∈ S, IsDeltaFactor p P) : S.prod.eval 1 = 1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons, eval_mul, (h a (Multiset.mem_cons_self _ _)).normalized,
      ih (fun _ hm ↦ h _ (Multiset.mem_cons_of_mem hm)), one_mul]

theorem factors_unique (h : ∀ P ∈ S, IsDeltaFactor p P)
    (k : ∀ Q ∈ T, IsDeltaFactor p Q) (he : S.prod = T.prod) : S = T := by
  induction S using Multiset.induction_on generalizing T with
  | empty => exact ((factor_empty k).mp (he.symm.trans Multiset.prod_zero)).symm
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons] at he
    obtain ⟨b, hb, hab⟩ := exists_associated_mem_of_dvd_prod ha.irreducible.prime
      (fun Q hQ ↦ (k Q hQ).irreducible.prime) (show a ∣ T.prod from ⟨_, he.symm⟩)
    have eq := normalized_associated one_ne_zero ha.normalized (k b hb).normalized hab
    subst b
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.prod_cons] at he
    rw [ih (T := t) (fun _ hm ↦ h _ (Multiset.mem_cons_of_mem hm))
      (fun _ hm ↦ k _ (Multiset.mem_cons_of_mem hm))
      (mul_left_cancel₀ ha.irreducible.ne_zero he)]

theorem factors_recover (hp : 1 < p)
    (h : ∀ P ∈ S, IsDeltaFactor p P) (k : ∀ Q ∈ T, IsDeltaFactor p Q)
    (he : expand ℚ (p ^ e) S.prod = expand ℚ (p ^ d) T.prod) :
    S = T ∧ (S ≠ 0 → e = d) := by
  obtain ⟨hs, hd⟩ := factors_recover_power hp h k he
  exact ⟨factors_unique h k hs, hd⟩

/-- A geometric factor divided by q takes the value one at one. -/
def deltaValues (q : ℕ) (S : Multiset ℚ[X]) : Multiset ℚ :=
  S.map fun P ↦ q * P.derivative.eval 1

theorem deltaValues_eq (he : S = T) (hd : S ≠ 0 → e = d) :
    deltaValues (p ^ e) S = deltaValues (p ^ d) T := by
  subst T
  by_cases hs : S = 0
  · simp [deltaValues, hs]
  rw [hd hs]

end Ramification
