/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpParameter

/-! # Stalk images in the two charts of the rational parameter -/

@[expose] public section

open Curves IntermediateField IsLocalRing

namespace Ramification.Sharp

variable {k F E A B : Type*} [Field k] [Field F] [Field E] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra k F] [Algebra k E]
  (i : A →ₐ[k] B) [IsLocalHom i] (j : B →ₐ[k] F) (g : F →ₐ[k] E)
  {p q : ℕ} {z : F} {x y : E} {a : k}

theorem recover_inverse {t r c : B} (hc : c ∈ i.range) (ht : t ^ q ∈ i.range)
    (hr : r ∈ i.range) (he : (1 + c * t ^ (q + 1)) * r = t) : t ∈ i.range := by
  have hu : IsUnit (1 - c * r * t ^ q) := by
    apply isUnit_of_dvd_one
    refine ⟨1 + c * t ^ (q + 1), ?_⟩
    rw [pow_succ] at he ⊢
    linear_combination c * t ^ q * he
  refine local_divide i hu (i.range.sub_mem (one_mem _) (mul_mem (mul_mem hc hr) ht)) hr ?_
  rw [pow_succ] at he
  linear_combination -he

theorem infinity_identity {u r c : E} (hu : u ≠ 0)
    (hr : (1 + c * u⁻¹ ^ (q + 1)) * r = u⁻¹)
    (hy : y ^ q = c + u ^ (q + 1)) : r = (u / y) ^ q := by
  have he : y ^ q * r = u ^ q := by
    rw [hy]
    rw [inv_pow] at hr
    have h := congrArg (u ^ (q + 1) * ·) hr
    change _ * (_ * r) = _ * u⁻¹ at h
    rw [← mul_assoc, mul_add, mul_one, ← mul_assoc, mul_right_comm _ c,
      mul_inv_cancel₀ (pow_ne_zero _ hu), one_mul, add_comm,
      show u ^ (q + 1) * u⁻¹ = u ^ q by rw [pow_succ, mul_assoc, mul_inv_cancel₀ hu, mul_one]] at h
    exact h
  have hn : y ^ q ≠ 0 := left_ne_zero_of_mul (he ▸ pow_ne_zero _ hu : y ^ q * r ≠ 0)
  rw [div_pow, eq_div_iff hn, mul_comm, he]

variable (hpq : p ∣ q) (hx : g z ^ p = x ^ q)
  (hy : y ^ q = algebraMap k E a + g z ^ (q + 1))
  (h : ∀ b ξ, g (j b) = ξ ^ q → b ∈ i.range)

omit [IsLocalHom i] in
include hx hy h in
theorem finite_powers {t : B} (ht : j t = z) :
    t ^ p ∈ i.range ∧ t ^ (q + 1) ∈ i.range := by
  refine ⟨h _ x (by rw [map_pow, ht, map_pow, hx]), ?_⟩
  have hm := h (algebraMap k B a + t ^ (q + 1)) y (by
    rw [map_add, map_pow, ht, map_add, map_pow, j.commutes, g.commutes, hy])
  simpa using i.range.sub_mem hm (i.range.algebraMap_mem a)

include hpq hx hy h in
theorem infinity_mem [IsLocalRing B] (hz : z ≠ 0) {t : B} (ht : j t = z⁻¹)
    (hn : ¬ IsUnit t) : t ∈ i.range := by
  have hm : t ^ p ∈ i.range := h _ x⁻¹ (by
    rw [map_pow, ht, map_pow, map_inv₀ g, inv_pow, hx, inv_pow])
  have hu : IsUnit (1 + algebraMap k B a * t ^ (q + 1)) := by
    apply isUnit_of_mem_nonunits_one_sub_self
    rw [← mem_maximalIdeal, pow_succ, ← mul_assoc, show ∀ b : B, 1 - (1 + b) = -b by
      intro b; ring]
    exact (maximalIdeal B).neg_mem (Ideal.mul_mem_left _ _ hn)
  obtain ⟨r, hr⟩ := (hu.dvd : _ ∣ t)
  refine recover_inverse i (i.range.algebraMap_mem a) ?_ (h r (g z / y) ?_) hr.symm
  · obtain ⟨d, hd⟩ := hpq
    rw [hd, pow_mul]
    exact pow_mem hm _
  · apply infinity_identity ((map_ne_zero_iff g g.injective).mpr hz) _ hy
    have he := congrArg (fun b ↦ g (j b)) hr.symm
    simpa only [map_mul, map_add, map_one, j.commutes, g.commutes, map_pow, ht,
      map_inv₀] using he

include hpq hx hy h in
theorem chart_support [IsLocalRing B] (hj : Function.Injective j) (hz : Transcendental k z)
    (hg : adjoin k {z} = ⊤) (hc : (∃ t, j t = z) ∨ (∃ t, j t = z⁻¹))
    (hn : ¬ Function.Surjective i) :
    ∃ t, j t = z ∧ ¬ IsUnit t ∧ t ^ p ∈ i.range ∧ t ^ (q + 1) ∈ i.range := by
  have hf : ∃ t, j t = z := by
    rcases hc with hf | ⟨t, ht⟩
    · exact hf
    by_cases hu : IsUnit t
    · obtain ⟨b, hb⟩ := (hu.dvd : t ∣ 1)
      exact ⟨b, by
        have he := congrArg j hb
        rw [map_one, map_mul, ht] at he
        exact mul_left_cancel₀ (inv_ne_zero hz.ne_zero) (he.symm.trans
          (inv_mul_cancel₀ hz.ne_zero).symm)⟩
    obtain ⟨b, hb⟩ := infinity_mem i j g hpq hx hy h hz.ne_zero ht hu
    exact (hn (rational_stalk_inv i j hj hz hg ⟨b, (congrArg j hb).trans ht⟩)).elim
  obtain ⟨t, ht⟩ := hf
  have hm := finite_powers i j g hx hy h ht
  refine ⟨t, ht, fun hu ↦ hn (rational_stalk i j hj hz hg ?_), hm⟩
  obtain ⟨b, hb⟩ := local_coprime_powers i hpq hu hm.1 hm.2
  exact ⟨b, (congrArg j hb).trans ht⟩

end Ramification.Sharp
