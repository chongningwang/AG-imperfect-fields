/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RationalStalk
public import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Local generation in quadratic extensions -/

@[expose] public section

open IntermediateField IsLocalRing

namespace Curves

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {z : F} {c d : K}

theorem quadratic_span (hz : z ^ 2 = algebraMap K F c + algebraMap K F d * z)
    (hg : adjoin K {z} = ⊤) (x : F) :
    ∃ a b : K, x = algebraMap K F a + algebraMap K F b * z := by
  have hx : x ∈ adjoin K {z} := by rw [hg]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => exact ⟨0, 1, by simp [Set.mem_singleton_iff.mp ha]⟩
  | algebraMap a => exact ⟨a, 0, by simp⟩
  | add _ _ _ _ h g =>
    obtain ⟨a, b, rfl⟩ := h
    obtain ⟨u, v, rfl⟩ := g
    exact ⟨a + u, b + v, by simp only [map_add]; ring⟩
  | mul _ _ _ _ h g =>
    obtain ⟨a, b, rfl⟩ := h
    obtain ⟨u, v, rfl⟩ := g
    refine ⟨a * u + b * v * c, a * v + b * u + b * v * d, ?_⟩
    simp only [map_mul, map_add]
    linear_combination algebraMap K F b * algebraMap K F v * hz
  | inv x _ h =>
    obtain ⟨a, b, he⟩ := h
    let N := a * (a + b * d) - b ^ 2 * c
    have hn : x * (algebraMap K F (a + b * d) - algebraMap K F b * z) =
        algebraMap K F N := by
      rw [he]
      simp only [N, map_sub, map_mul, map_add, map_pow]
      linear_combination -(algebraMap K F b ^ 2) * hz
    by_cases hN : N = 0
    · rw [hN, map_zero, mul_eq_zero] at hn
      rcases hn with h0 | h0
      · exact ⟨0, 0, by simp [h0]⟩
      · exact ⟨(a + (a + b * d))⁻¹, 0, by rw [he, ← sub_eq_zero.mp h0]; simp⟩
    refine ⟨(a + b * d) / N, -b / N, ?_⟩
    rw [map_div₀, map_div₀, map_neg, div_mul_eq_mul_div, ← add_div, neg_mul, ← sub_eq_add_neg]
    have h0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hN
    rw [eq_div_iff h0, ← hn, inv_mul_cancel_left₀ (left_ne_zero_of_mul
      (hn ▸ h0 : x * _ ≠ 0))]

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

def DivisionClosed (A : Subalgebra k B) : Prop :=
  ∀ {x y : B}, IsUnit x → x ∈ A → x * y ∈ A → y ∈ A

theorem divisionClosed_range {R : Type*} [CommRing R] [Algebra k R] (i : R →ₐ[k] B)
    [IsLocalHom i] : DivisionClosed i.range :=
  fun hu hx hy ↦ local_divide i hu hx hy rfl

variable [Algebra k F] [Algebra B F] [IsScalarTower k B F] [IsDomain B] [IsFractionRing B F]
  {A : Subalgebra k B} (ha : DivisionClosed A)

omit [IsDomain B] in
include ha in
theorem contains_rational [Algebra k K] [IsScalarTower k K F] {t : K}
    (ht : Transcendental k t) (hg : adjoin k {t} = ⊤) {u : B} (hu : u ∈ A)
    (he : algebraMap B F u = algebraMap K F t)
    (b : B) (r : K) (hb : algebraMap B F b = algebraMap K F r) : b ∈ A := by
  let j := IsScalarTower.toAlgHom k B F
  let g := IsScalarTower.toAlgHom k K F
  change j u = g t at he
  change j b = g r at hb
  obtain ⟨a, d, hc, h⟩ := coprime_fraction ht hg r
  have hm : Polynomial.aeval u d * b = Polynomial.aeval u a := by
    apply IsFractionRing.injective B F
    change j _ = j _
    rw [map_mul, hb, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      he, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ← map_mul, mul_comm, h]
  have hp (f : Polynomial k) : Polynomial.aeval u f ∈ A :=
    (show Polynomial.aeval (A.val ⟨u, hu⟩) f ∈ A by
      rw [Polynomial.aeval_algHom_apply]; exact Subtype.property _)
  exact ha ((hc.symm.map (Polynomial.aeval u).toRingHom).isUnit_of_dvd ⟨b, hm.symm⟩)
    (hp d) (hm.symm ▸ hp a)

omit [Algebra k F] [IsScalarTower k B F] [IsDomain B] [IsFractionRing B F] in
theorem inverse_nonunit {x : F} (hx : ¬ IsLocalization.IsInteger B x)
    {v : B} (hv : algebraMap B F v = x⁻¹) : ¬ IsUnit v := by
  intro hu
  obtain ⟨b, hb⟩ := (hu.dvd : v ∣ 1)
  have h := congrArg (algebraMap B F) hb
  rw [map_one, map_mul, hv] at h
  have hn : x ≠ 0 := by intro h0; simp [h0] at h
  exact hx ⟨b, mul_left_cancel₀ (inv_ne_zero hn) (h.symm.trans (inv_mul_cancel₀ hn).symm)⟩

omit [Algebra k F] [IsScalarTower k B F] in
include ha in
theorem contains_artin [ValuationRing B] [CharP F 2]
    (hc : ∀ (b : B) (r : K), algebraMap B F b = algebraMap K F r → b ∈ A)
    {u : B} (hu : u ∈ A) (he : algebraMap B F u = z)
    (hz : z ^ 2 - z = algebraMap K F c) (hg : adjoin K {z} = ⊤) (b : B) : b ∈ A := by
  have hz' : z ^ 2 = algebraMap K F c + algebraMap K F 1 * z := by
    rw [map_one, one_mul]; exact sub_eq_iff_eq_add.mp hz
  obtain ⟨r, s, hb⟩ := quadratic_span hz' hg (algebraMap B F b)
  by_cases hs : IsLocalization.IsInteger B (algebraMap K F s)
  · obtain ⟨v, hv⟩ := hs
    have hr := hc (b - v * u) r (by rw [map_sub, map_mul, hv, he, hb, add_sub_cancel_right])
    simpa using A.add_mem hr (A.mul_mem (hc v s hv) hu)
  obtain ⟨v, hv⟩ := (ValuationRing.isInteger_or_isInteger B _).resolve_left hs
  have hn := inverse_nonunit hs hv
  have hs' : algebraMap K F s ≠ 0 := fun h0 ↦ hs ⟨0, by rw [h0, map_zero]⟩
  have h1 := hc (v * b - u) (s⁻¹ * r) (by
    rw [map_sub, map_mul, he, hv, hb, mul_add, inv_mul_cancel_left₀ hs',
      add_sub_cancel_right, map_mul, map_inv₀])
  have hm : v * b ∈ A := by simpa using A.add_mem h1 hu
  have hunit : IsUnit (1 - v * b) := by
    apply isUnit_of_mem_nonunits_one_sub_self
    rw [sub_sub_cancel]
    exact fun h ↦ hn (isUnit_of_mul_isUnit_left h)
  apply ha hunit (A.sub_mem (one_mem _) hm)
  apply hc _ (r - s⁻¹ * r ^ 2 - s * c)
  rw [map_mul, map_sub, map_one, map_mul, hv, hb, map_sub, map_sub, map_mul, map_inv₀,
    map_pow, map_mul, ← hz]
  field_simp
  ring_nf
  simp [show (2 : F) = 0 by simpa using CharP.cast_eq_zero F 2]

end Curves
