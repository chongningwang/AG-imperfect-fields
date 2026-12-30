/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RationalGenerators
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # A rational coordinate in a local subring determines the whole branch -/

@[expose] public section

open IntermediateField Polynomial

namespace Curves

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {z : F}

theorem coprime_fraction (ht : Transcendental k z) (hg : adjoin k {z} = ⊤) (x : F) :
    ∃ a b : k[X], IsCoprime a b ∧ x * aeval z b = aeval z a := by
  let i := RatFunc.algEquivOfTranscendental z ht
  let r := i.symm ⟨x, by rw [hg]; trivial⟩
  have he : x = aeval z r.num / aeval z r.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply z ht]
    exact congrArg Subtype.val (i.apply_symm_apply ⟨x, by rw [hg]; trivial⟩).symm
  refine ⟨r.num, r.denom, r.isCoprime_num_denom, (eq_div_iff ?_).mp he⟩
  exact (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr r.denom_ne_zero

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (i : A →ₐ[k] B) [IsLocalHom i] (j : B →ₐ[k] F) (hj : Function.Injective j)

theorem local_divide {u v w : B} (hu : IsUnit u) (hu' : u ∈ i.range) (hv : v ∈ i.range)
    (he : u * w = v) : w ∈ i.range := by
  obtain ⟨a, rfl⟩ := hu'
  obtain ⟨b, rfl⟩ := hv
  have ha := IsLocalHom.map_nonunit (f := i) a hu
  obtain ⟨c, hc⟩ := (ha.dvd : a ∣ b)
  exact ⟨c, hu.mul_left_cancel (by rw [← map_mul, ← hc, he])⟩

theorem local_coprime_powers {t : B} {p q : ℕ} (hpq : p ∣ q) (hu : IsUnit t)
    (hp : t ^ p ∈ i.range) (hq : t ^ (q + 1) ∈ i.range) : t ∈ i.range := by
  obtain ⟨d, rfl⟩ := hpq
  exact local_divide i (hu.pow (p * d)) (by rw [pow_mul]; exact pow_mem hp d) hq
    (pow_succ t _).symm

include hj

theorem rational_stalk (ht : Transcendental k z) (hg : adjoin k {z} = ⊤)
    (hz : ∃ a : A, j (i a) = z) : Function.Surjective i := by
  obtain ⟨a, rfl⟩ := hz
  intro b
  obtain ⟨u, v, hc, he⟩ := coprime_fraction ht hg (j b)
  have hm : i (aeval a v) * b = i (aeval a u) := by
    apply hj
    rw [map_mul, mul_comm, ← aeval_algHom_apply i, ← aeval_algHom_apply i,
      ← aeval_algHom_apply j, ← aeval_algHom_apply j, he]
  have hv : IsUnit (aeval a v) := IsLocalHom.map_nonunit (f := i) _
    (((hc.symm.map (aeval a).toRingHom).map i.toRingHom).isUnit_of_dvd ⟨b, hm.symm⟩)
  obtain ⟨c, hc⟩ := (hv.dvd : aeval a v ∣ aeval a u)
  exact ⟨c, (hv.map i).mul_left_cancel (by rw [← map_mul, ← hc, hm])⟩

theorem rational_stalk_inv (ht : Transcendental k z) (hg : adjoin k {z} = ⊤)
    (hz : ∃ a : A, j (i a) = z⁻¹) : Function.Surjective i := by
  refine rational_stalk i j hj ?_ ?_ hz
  · intro h
    apply ht
    simpa using h.inv
  · apply top_unique
    rw [← hg]
    apply adjoin_simple_le_iff.mpr
    simpa using (adjoin k {z⁻¹}).inv_mem (mem_adjoin_simple_self k z⁻¹)

end Curves
