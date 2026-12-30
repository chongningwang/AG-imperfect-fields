/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryRestriction

/-! # The unique possible centre for a nondegenerate binary restriction -/

public section

open IsLocalRing

namespace Surfaces.Eff

namespace DoublePoint

open QuadraticTransform

universe u

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {x y z f a b c d : R} {B : StalkClass.{u}}

set_option synthInstance.maxHeartbeats 80000 in
/-- The origin on a plane chart has the three indicated parameters. -/
theorem chart_origin (hx : x ∈ maximalIdeal R)
    (P : PrimeSpectrum (Chart x)) (hit : algebraMap R (Chart x) x ∈ P.asIdeal)
    {u v : Chart x} (gen : Algebra.adjoin R {u,v} = ⊤)
    (hu : u ∈ P.asIdeal) (hv : v ∈ P.asIdeal) :
    Ideal.span {algebraMap R (Chart x) x, u, v} = P.asIdeal := by
  let i := algebraMap R (Chart x)
  let I := Ideal.span {i x, u, v}
  have le : I ≤ P.asIdeal := Ideal.span_le.mpr
    (Set.insert_subset hit (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)))
  have sub : (maximalIdeal R).map i ≤ I := by
    rw [show (maximalIdeal R).map i = Ideal.span {i x} from
      Ideal.map_algebraMap_affineBlowup (S := Localization.Away x) hx]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  refine le_antisymm le ?_
  intro w hw
  let q := Ideal.Quotient.mk I
  have h : q w ∈ (q.comp i).range := by
    have mem : w ∈ Algebra.adjoin R {u,v} := gen.symm ▸ Algebra.mem_top
    clear hw
    induction mem using Algebra.adjoin_induction with
    | mem r hr =>
      have m : r ∈ I := Ideal.subset_span (Set.subset_insert _ _ hr)
      rw [show q r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr m]
      exact zero_mem _
    | algebraMap r => exact ⟨r, rfl⟩
    | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
    | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k
  obtain ⟨r, hr⟩ := h
  have dif : w - i r ∈ I := Ideal.Quotient.eq.mp hr.symm
  have m : i r ∈ P.asIdeal := by simpa using P.asIdeal.sub_mem hw (le dif)
  have hm : r ∈ maximalIdeal R := (mem_maximalIdeal _).mpr fun unit ↦
    P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem m (unit.map i))
  simpa using I.add_mem dif (sub (Ideal.mem_map_of_mem i hm))

/-- A singular direction cannot have nonzero y-coordinate. -/
theorem exclude_side (dim : ringKrullDim R = 3)
    (gen : Ideal.span {x,y,z} = maximalIdeal R)
    (det : IsUnit (det₂ a b c)) (eq : f = quad x y z a b c d 0 0) :
    ¬ OnChart y f B := by
  rintro ⟨P, _, hit, t, ht, et, _⟩
  have g : Ideal.span {y,z,x} = maximalIdeal R := by
    rw [← gen]
    congr 1
    ext
    simp
    tauto
  obtain ⟨u, v, hu, hv, _⟩ := chart_ratios g
  have rot : f = quad y z x c 0 d a b 0 := by rw [eq]; unfold quad; ring
  rw [rot] at et
  rw [divide_quad hu hv et] at ht
  obtain ⟨gy, gz, _⟩ := chart_gradient dim g P hit hu hv ht
  simp only [map_zero, zero_mul, add_zero] at gy gz
  have m := polar_zero (map_det₂ (algebraMap R (Chart y)) det) P.asIdeal
    (u := 1) (v := u) (by simpa using gy) (by simpa [add_comm] using gz)
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr m.1)

/-- On the surviving chart the two ratios vanish. The coefficient of x²
vanishes as well, so a nonsingular ternary form has no singular successor. -/
theorem radical_point (dim : ringKrullDim R = 3)
    (gen : Ideal.span {x,y,z} = maximalIdeal R)
    (det : IsUnit (det₂ a b c)) (eq : f = quad x y z a b c d 0 0)
    (P : PrimeSpectrum (Chart x)) (hit : algebraMap R (Chart x) x ∈ P.asIdeal)
    {u v : Chart x} (hu : algebraMap R (Chart x) x * u = algebraMap R (Chart x) y)
    (hv : algebraMap R (Chart x) x * v = algebraMap R (Chart x) z)
    {t : Chart x} (ht : t ∈ P.asIdeal ^ 2)
    (et : algebraMap R (Chart x) f = algebraMap R (Chart x) x ^ 2 * t) :
    u ∈ P.asIdeal ∧ v ∈ P.asIdeal ∧ d ∈ maximalIdeal R := by
  rw [eq] at et
  rw [divide_quad hu hv et] at ht
  obtain ⟨_, gy, gz⟩ := chart_gradient dim gen P hit hu hv ht
  simp only [map_zero, add_zero] at gy gz
  let i := algebraMap R (Chart x)
  obtain ⟨mu, mv⟩ := polar_zero (map_det₂ i det) P.asIdeal gy gz
  refine ⟨mu, mv, ?_⟩
  have hm := Ideal.pow_le_self (by decide : 2 ≠ 0) ht
  simp only [quad, map_zero, zero_mul, add_zero, mul_one, one_mul] at hm
  have low := P.asIdeal.add_mem (P.asIdeal.add_mem
    (P.asIdeal.mul_mem_left (i a) (P.asIdeal.pow_mem_of_mem mu 2 (by decide)))
    (P.asIdeal.mul_mem_left (i b * u) mv))
    (P.asIdeal.mul_mem_left (i c) (P.asIdeal.pow_mem_of_mem mv 2 (by decide)))
  have md : i d ∈ P.asIdeal := by simpa [i] using P.asIdeal.sub_mem hm low
  exact (mem_maximalIdeal _).mpr fun unit ↦
    P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem md (unit.map i))

end DoublePoint
end Surfaces.Eff
