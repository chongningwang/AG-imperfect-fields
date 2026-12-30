/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EvenData

/-! # Separating the normalization contribution by its symmetric product -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

theorem symmetric_mul (P Q : ℚ[X]) :
    symmetricProduct (P * Q) = symmetricProduct P * symmetricProduct Q := by
  simp only [symmetricProduct, reverse_mul_of_domain]
  ring

theorem symmetric_one {P : ℚ[X]} (h : P.eval 1 = 1) :
    (symmetricProduct P).eval 1 = 1 := by
  rw [symmetricProduct, eval_mul, eval_one_reverse, h, one_mul]

theorem symmetric_separate {P Q A B : ℚ[X]} (hp : CircleRoots P) (hq : CircleRoots Q)
    (ha : IsCoprime A A.reverse) (hb : IsCoprime B B.reverse)
    (ha1 : A.eval 1 = 1) (hb1 : B.eval 1 = 1)
    (he : symmetricProduct (P * A) = symmetricProduct (Q * B)) :
    symmetricProduct A = symmetricProduct B := by
  rw [symmetric_mul, symmetric_mul] at he
  apply normalized_associated one_ne_zero (symmetric_one ha1) (symmetric_one hb1)
  apply associated_of_dvd_dvd
  · exact (circle_coprime hq ha).symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
  · exact (circle_coprime hp hb).symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left _ _)

variable {p e m : ℕ} {f g a b : ℝ → ℝ} {S T : Multiset ℚ[X]}

theorem GeometricFactors.product (h : GeometricFactors p e f a S) (hp : 1 < p)
    {d : ℕ} (hd : 0 < d) {P : ℚ[X]} (hc : CircleRoots P) (h1 : P.eval 1 = 1)
    (hu : ∀ t : ℝ, atExp P t = Real.exp (-(f - a) (d * t))) :
    let B := expand ℚ d (expand ℚ (p ^ e) S.prod)
    (P * B).coeff 0 ≠ 0 ∧ B.eval 1 = 1 ∧ (P * B).eval 1 = 1 ∧
      ∀ t : ℝ, atExp (P * B) t = Real.exp (-f (d * t)) := by
  intro B
  have he : B.eval 1 = 1 := by simp only [B, expand_eval, one_pow, factor_prod_one h.factors]
  refine ⟨?_, he, by rw [eval_mul, he, h1, one_mul], fun t ↦ ?_⟩
  · rw [mul_coeff_zero]
    apply mul_ne_zero hc.constant
    unfold B
    rw [coeff_expand hd, ite_eq_left (dvd_zero _), Nat.zero_div,
      coeff_expand (pow_pos (by omega : 0 < p) e), ite_eq_left (dvd_zero _), Nat.zero_div]
    exact (multiset_positive (S := S) fun F hm ↦
      ⟨(h.factors F hm).nonneg, (h.factors F hm).constant_pos⟩).2.ne'
  · unfold B
    rw [atExp_mul, hu, atExp_expand, h.expanded, ← Real.exp_add, Pi.sub_apply]
    congr 1
    ring

theorem GeometricFactors.even_part (h : GeometricFactors p e f a S)
    (k : GeometricFactors p m g b T) (hp : 1 < p) (hf : CircleLoss (f - a))
    (hg : CircleLoss (g - b)) (obs : SameEven f g) : a = b := by
  obtain ⟨d, hd, P, Q, hP, hQ, h1, k1, hu, ku⟩ := hf.common hg
  obtain ⟨h0, ha, h2, h3⟩ := h.product hp hd hP h1 hu
  obtain ⟨k0, hb, k2, k3⟩ := k.product hp hd hQ k1 ku
  have he := obs.polynomial h.analytic k.analytic d h0 k0 h2 k2 h3 k3
  have hs := symmetric_separate hP hQ
    (coprime_reverse_expand (coprime_reverse_expand (factor_prod_coprime h.factors h.factors) _) _)
    (coprime_reverse_expand (coprime_reverse_expand (factor_prod_coprime k.factors k.factors) _) _)
    ha hb he
  rw [symmetric_expand _ d, symmetric_expand _ d, expand_inj hd] at hs
  have eq := symmetric_recover h.factors k.factors hp hs
  funext t
  apply neg_injective
  apply Real.exp_injective
  rw [← h.expanded, ← k.expanded, eq]

end Ramification
