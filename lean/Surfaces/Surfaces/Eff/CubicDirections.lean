/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CubicRoot

/-! # Multiple roots in the two charts of the exceptional line -/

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

theorem Live.directions (l : Live k f) (gen : Ideal.span {x,y,z} = 𝔪)
    (ua : IsUnit a) (mr : r ∈ 𝔪 ^ 4)
    (eq : f = a * z ^ 2 + x * (b * y ^ 2 + d * x ^ 2) + r) :
    HasLift k x y z f ∨ HasLift k y x z f := by
  have mx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have my : y ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  apply l.xy gen ua
  convert add_mem (add_mem ((𝔪 ^ 3 : Ideal R).mul_mem_left b (mem_three mx my my))
    ((𝔪 ^ 3 : Ideal R).mul_mem_left d (mem_three mx mx mx)))
    (Ideal.pow_le_pow_right (by decide : 3 ≤ 4) mr) using 1
  rw [eq]; ring

theorem Lift.multiple (h : Lift k x y z f g U V t) {c e : R} {G : T}
    (ua : IsUnit a)
    (eq : t = g a * V ^ 2 + g x * (g e + g b * U + g c * U ^ 2 + g d * U ^ 3 + g x * G)) :
    V ∈ 𝔫 ∧ g e + g b * U + g c * U ^ 2 + g d * U ^ 3 ∈ 𝔫 ∧
    g b + 2 * g c * U + 3 * g d * U ^ 2 ∈ 𝔫 := by
  obtain ⟨mv,mh,m⟩ := h.root ua eq
  refine ⟨mv, ?_, h.test mv e b c d ?_⟩
  · simpa using sub_mem mh ((𝔫).mul_mem_right G h.mx)
  · let I := Ideal.span {g x,V} ⊔ 𝔫 ^ 2
    have mx : g x ∈ I := Ideal.mem_sup_left (Ideal.subset_span (by simp))
    simpa using sub_mem m (I.mul_mem_right G mx)

theorem Lift.finite (h : Lift k x y z f g U V t) (ua : IsUnit a)
    (mr : r ∈ 𝔪 ^ 4) (eq : f = a * z ^ 2 + x * (b * y ^ 2 + d * x ^ 2) + r) :
    V ∈ 𝔫 ∧ g d + g b * U ^ 2 ∈ 𝔫 ∧ 2 * g b * U ∈ 𝔫 ∧
      ∃ G, t = g a * V ^ 2 + g x * (g d + g b * U ^ 2 + g x * G) := by
  obtain ⟨G,hr⟩ := h.div 4 mr
  have e : t = g a * V ^ 2 + g x * (g d + g b * U ^ 2 + g x * G) := by
    apply h.divide
    rw [eq]
    simp only [map_add, map_mul, map_pow, ← h.hu, ← h.hv, hr]
    ring
  have m := h.multiple (e := d) (b := 0) (c := b) (d := 0) (G := G) ua (by simpa using e)
  simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add] at m
  exact ⟨m.1,m.2.1,m.2.2,G,e⟩

theorem Lift.infinity (h : Lift k y x z f g U V t) (ua : IsUnit a)
    (mr : r ∈ 𝔪 ^ 4) (eq : f = a * z ^ 2 + x * (b * y ^ 2 + d * x ^ 2) + r) :
    V ∈ 𝔫 ∧ g b * U + g d * U ^ 3 ∈ 𝔫 ∧ g b + 3 * g d * U ^ 2 ∈ 𝔫 := by
  obtain ⟨G,hr⟩ := h.div 4 mr
  have e : t = g a * V ^ 2 + g y * (g b * U + g d * U ^ 3 + g y * G) := by
    apply h.divide
    rw [eq]
    simp only [map_add, map_mul, map_pow, ← h.hu, ← h.hv, hr]
    ring
  simpa using h.multiple (e := 0) (b := b) (c := 0) (d := d) (G := G) ua (by simpa using e)

theorem Lift.exclude_infinity (h : Lift k y x z f g U V t) (ua : IsUnit a)
    (ub : IsUnit b) (mr : r ∈ 𝔪 ^ 4)
    (eq : f = a * z ^ 2 + x * (b * y ^ 2 + d * x ^ 2) + r) : False := by
  obtain ⟨_,m,n⟩ := h.infinity ua mr eq
  have mu : U ∈ 𝔫 := by
    apply ((𝔫).unit_mul_mem_iff_mem (h.live.two.mul (ub.map g))).mp
    convert sub_mem ((𝔫).mul_mem_left 3 m) ((𝔫).mul_mem_left U n) using 1
    ring
  apply (mem_maximalIdeal _).mp _ (ub.map g)
  simpa using sub_mem n ((𝔫).mul_mem_left (3 * g d) ((𝔫).pow_mem_of_mem mu 2 (by decide)))

end DoublePoint
end Surfaces.Eff
