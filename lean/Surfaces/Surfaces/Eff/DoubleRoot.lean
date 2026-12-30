/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CubicDirections

/-! # Persistence at a double root -/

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

theorem Live.persist_eq (l : Live k f) (gen : Ideal.span {x,y,z} = 𝔪)
    (ua : IsUnit a) (ub : IsUnit b)
    (eq : f = a * z ^ 2 + x * (b * y ^ 2 + x * d)) : Persistent x f := by
  have md := diag_zero l.two l.no gen ua (d := d) (b := b * y) (by rw [eq]; ring)
  obtain ⟨c,e,h,rfl⟩ := linear_expansion gen md
  obtain ⟨i,hi⟩ := (l.two.mul ua).exists_right_inv
  let s := i * h
  have mx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have gx : Ideal.span {x,y,z + s * x * x} = 𝔪 := by
    simpa using (span_translate x y z 0 (s*x)).trans gen
  apply persistent_form l.two gx ua ub (e := e) (d := c)
    ((𝔪 ^ 4 : Ideal R).mul_mem_left (-a * s ^ 2) (Ideal.pow_mem_pow mx 4))
  rw [eq]
  unfold s
  linear_combination -(h*x^2*z) * hi

theorem Lift.persist (h : Lift k x y z f g U V t) (ua : IsUnit a)
    (ub : IsUnit b) (mr : r ∈ 𝔪 ^ 4)
    (eq : f = a * z ^ 2 + x * (b * y ^ 2 + d * x ^ 2) + r) :
    Persistent (g x) t := by
  obtain ⟨mv,m,n,G,form⟩ := h.finite ua mr eq
  have mu := ((𝔫).unit_mul_mem_iff_mem (h.live.two.mul (ub.map g))).mp n
  have md : g d ∈ 𝔫 := by
    simpa using sub_mem m ((𝔫).mul_mem_left (g b) ((𝔫).pow_mem_of_mem mu 2 (by decide)))
  have small : d ∈ 𝔪 := (mem_maximalIdeal _).mpr fun unit ↦
    (mem_maximalIdeal _).mp md (unit.map g)
  obtain ⟨D,hD⟩ := h.div 1 (show d ∈ 𝔪 ^ 1 by simpa using small)
  rw [pow_one] at hD
  apply h.live.persist_eq (h.gen mu mv) (ua.map g) (ub.map g) (d := D + G)
  rw [form, hD]; ring

/-- The same denominator and its image work at successive stages. -/
theorem Persistent.step (h : Persistent x f) (l : Live k f) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T)
      (g : R →+* T) (t : T), Live k t ∧ Persistent (g x) t ∧
        Scales g x ∧ g x ≠ 0 ∧ g f = g x ^ 2 * t := by
  obtain ⟨y,z,a,b,d,r,gen,ua,ub,mr,eq⟩ := h
  rcases l.directions gen ua mr eq with
    ⟨T,_,_,g,U,V,t,H⟩ | ⟨T,_,_,g,U,V,t,H⟩
  · exact ⟨T, inferInstance, inferInstance, g, t, H.live, H.persist ua ub mr eq,
      H.scale, H.nz, H.eq⟩
  · exact (H.exclude_infinity ua ub mr eq).elim

end DoublePoint
end Surfaces.Eff
