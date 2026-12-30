/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoubleRoot

/-! # A triple root forces a double root on the next chart -/

public section

open IsLocalRing

namespace Surfaces.Eff
namespace DoublePoint

open QuadraticTransform

universe u

variable {R : Type u} [CommRing R]

local notation "𝔪" => maximalIdeal R

variable {k : Type u} [Field k] [Infinite k] [IsRegularLocalRing R]
    {x y z f a b d r : R}

variable {T : Type u} [CommRing T] [IsRegularLocalRing T] {g : R →+* T} {U V t : T}

local notation "𝔫" => maximalIdeal T

theorem Live.triple_unit (l : Live k f) (gen : Ideal.span {x,y,z} = 𝔪)
    (ua : IsUnit a) (mr : r ∈ 𝔪 ^ 3)
    (eq : f = a * z ^ 2 + x * (d * x ^ 2 + r)) : IsUnit d := by
  by_contra bad
  have mx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  apply l.nonzero gen ua
  rw [eq, add_sub_cancel_left]
  apply mem_four mx
  rw [pow_two, ← mul_assoc]
  exact add_mem (mem_three ((mem_maximalIdeal _).mpr bad) mx mx) mr

theorem Lift.triple (h : Lift k y x z f g U V t)
    (ua : IsUnit a) (ud : IsUnit d) (mr : r ∈ 𝔪 ^ 3)
    (eq : f = a * z ^ 2 + x * (d * x ^ 2 + r)) : Persistent U t := by
  obtain ⟨G,hr⟩ := h.div 3 mr
  have form : t = g a * V ^ 2 + g y * (g d * U ^ 3 + g y * (U * G)) := by
    apply h.divide
    rw [eq]
    simp only [map_add, map_mul, map_pow, ← h.hu, ← h.hv, hr]
    ring
  obtain ⟨mv,m,_⟩ := h.root ua form
  have mu : U ∈ 𝔫 := by
    apply Ideal.IsPrime.mem_of_pow_mem inferInstance 3
    apply ((𝔫).unit_mul_mem_iff_mem (ud.map g)).mp
    simpa using sub_mem m ((𝔫).mul_mem_right (U * G) h.mx)
  have gen := swap_gen (h.gen mu mv)
  have err := mem_four h.mx ((𝔫 ^ 3 : Ideal T).mul_mem_left (g d) (Ideal.pow_mem_pow mu 3))
  have unit : IsUnit G := by
    by_contra bad
    apply h.live.nonzero gen (ua.map g)
    convert add_mem err (mem_four h.mx (mem_three h.mx mu ((mem_maximalIdeal _).mpr bad)))
      using 1
    rw [form]; ring
  exact ⟨g y,V,g a,G,0,_,gen,ua.map g,unit,err,by rw [form]; ring⟩

/-- Once the cubic has a distinguished factor, the triple case requires
just one more blowup. The new denominator is the ratio x/y. -/
theorem Triple.step (h : Triple x f) (l : Live k f) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T)
      (w t : T), Live k t ∧ Persistent w t := by
  obtain ⟨y,z,a,d,r,gen,ua,mr,eq⟩ := h
  have ud := l.triple_unit gen ua mr eq
  have mx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have form : f = a * z ^ 2 + x * (0 * y ^ 2 + d * x ^ 2) + x * r := by rw [eq]; ring
  rcases l.directions gen ua (mem_four mx mr) form with
    ⟨T,_,_,g,U,V,t,H⟩ | ⟨T,_,_,g,U,V,t,H⟩
  · have md : g d ∈ maximalIdeal T := by
      simpa using (H.finite ua (mem_four mx mr) form).2.1
    exact ((mem_maximalIdeal _).mp md (ud.map g)).elim
  · exact ⟨T, inferInstance, inferInstance, U, t, H.live, H.triple ua ud mr eq⟩

/-- K5. Starting from any presentation on the branch, after at most
two steps we have an equation with a persistent denominator. -/
theorem Live.reaches_persistent (l : Live k f) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T)
      (w t : T), Live k t ∧ Persistent w t := by
  obtain ⟨x,y,z,a,gen,ua,m⟩ := l.line
  have aux {p q : R} (ch : HasLift k p q z f) :
      ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T)
        (w t : T), Live k t ∧ Persistent w t := by
    obtain ⟨T,_,_,g,U,V,t,h⟩ := ch
    rcases h.first ua m with ⟨w,hw⟩ | tr
    · exact ⟨T, inferInstance, inferInstance, w, t, h.live, hw⟩
    · exact tr.step h.live
  exact (l.xy gen ua m).elim aux aux

end DoublePoint
end Surfaces.Eff
