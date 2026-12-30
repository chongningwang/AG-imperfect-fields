/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.DeltaRecovery

/-! # Recovering oriented delta factors from symmetric products -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification

def symmetricProduct (P : ℚ[X]) := P * P.reverse

theorem symmetric_expand (P : ℚ[X]) (q : ℕ) :
    symmetricProduct (expand ℚ q P) = expand ℚ q (symmetricProduct P) := by
  rw [symmetricProduct, symmetricProduct, reverse_expand, map_mul]

variable {p e d : ℕ} {S T : Multiset ℚ[X]}
  (h : ∀ P ∈ S, IsDeltaFactor p P) (k : ∀ P ∈ T, IsDeltaFactor p P)

include h in
theorem symmetric_witness (hne : S ≠ 0) :
    ∃ i, 0 < i ∧ i < p ∧ (symmetricProduct S.prod).coeff i ≠ 0 := by
  obtain ⟨i, hi, hl, hc⟩ := factor_witness h hne
  have hn := (multiset_positive (S := S) fun P hm ↦
    ⟨(h P hm).nonneg, (h P hm).constant_pos⟩).1
  have hr : ∀ j, 0 ≤ S.prod.reverse.coeff j := by
    intro j
    rw [coeff_reverse]
    exact hn _
  have hlc : 0 < S.prod.reverse.coeff 0 := by
    rw [coeff_zero_reverse]
    exact lt_of_le_of_ne (hn _) (leadingCoeff_ne_zero.mpr
      (show S.prod ≠ 0 from fun he ↦ hc (by rw [he, coeff_zero]))).symm
  exact ⟨i, hi, hl, (coeff_product_pos hn hr (lt_of_le_of_ne (hn i) hc.symm) hlc).ne'⟩

include h k in
theorem symmetric_cancel (he : symmetricProduct S.prod = symmetricProduct T.prod) :
    S.prod = T.prod := by
  exact normalized_associated one_ne_zero (factor_prod_one h) (factor_prod_one k)
    (associated_of_dvd_dvd ((factor_prod_coprime h k).dvd_of_dvd_mul_right
      ⟨_, he.symm⟩) ((factor_prod_coprime k h).dvd_of_dvd_mul_right ⟨_, he⟩))

include h k in
theorem symmetric_recover (hp : 1 < p)
    (he : symmetricProduct (expand ℚ (p ^ e) S.prod) =
      symmetricProduct (expand ℚ (p ^ d) T.prod)) :
    expand ℚ (p ^ e) S.prod = expand ℚ (p ^ d) T.prod := by
  rw [symmetric_expand, symmetric_expand] at he
  have empty (U : Multiset ℚ[X]) (hu : ∀ P ∈ U, IsDeltaFactor p P) :
      symmetricProduct U.prod = 1 ↔ U = 0 := by
    constructor
    · intro hh
      by_contra hn
      obtain ⟨i, hi, _, hc⟩ := symmetric_witness hu hn
      exact hc (by rw [hh, coeff_one, ite_eq_right hi.ne'])
    · rintro rfl
      rw [Multiset.prod_zero, symmetricProduct, one_mul]
      rw [show (1 : ℚ[X]) = C 1 from (map_one C).symm, reverse_C]
  have hz : S = 0 ↔ T = 0 := by
    rw [← empty S h, ← empty T k, ← expand_inj (pow_pos (by omega : 0 < p) e),
      map_one, he, ← expand_inj (pow_pos (by omega : 0 < p) d)
        (f := symmetricProduct T.prod) (g := 1), map_one]
  by_cases hs : S = 0
  · simp [hs, hz.mp hs]
  obtain ⟨rfl, hh⟩ := recover_power hp he (symmetric_witness h hs)
    (symmetric_witness k (mt hz.mpr hs))
  rw [symmetric_cancel h k hh]

end Ramification
