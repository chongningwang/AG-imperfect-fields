/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ConicGradient

/-! # Nondegenerate binary restrictions of quadratic equations -/

public section

open IsLocalRing

namespace Surfaces.Eff

namespace DoublePoint

variable {R : Type*} [CommRing R]

/-- The determinant of the polar matrix on the two transverse coordinates. -/
@[expose] def det₂ (a b c : R) := 4 * a * c - b ^ 2

theorem map_det₂ {T : Type*} [CommRing T] (i : R →+* T) {a b c : R}
    (det : IsUnit (det₂ a b c)) : IsUnit (det₂ (i a) (i b) (i c)) := by
  simpa only [det₂, map_sub, map_mul, map_pow, map_ofNat] using det.map i

theorem polar_zero {a b c u v : R} (det : IsUnit (det₂ a b c)) (I : Ideal R)
    (h : 2 * a * u + b * v ∈ I) (k : b * u + 2 * c * v ∈ I) :
    u ∈ I ∧ v ∈ I := by
  constructor
  · apply (I.unit_mul_mem_iff_mem det).mp
    convert I.sub_mem (I.mul_mem_left (2 * c) h) (I.mul_mem_left b k) using 1
    unfold det₂
    ring
  · apply (I.unit_mul_mem_iff_mem det).mp
    convert I.sub_mem (I.mul_mem_left (2 * a) k) (I.mul_mem_left b h) using 1
    unfold det₂
    ring

theorem span_translate (x y z r s : R) :
    Ideal.span {x, y + r * x, z + s * x} = Ideal.span {x,y,z} := by
  have aux (x y z r s : R) :
      Ideal.span {x, y + r * x, z + s * x} ≤ Ideal.span {x,y,z} := by
    let I := Ideal.span {x,y,z}
    have hx : x ∈ I := Ideal.subset_span (by simp)
    have hy : y ∈ I := Ideal.subset_span (by simp)
    have hz : z ∈ I := Ideal.subset_span (by simp)
    rw [Ideal.span_le]
    exact Set.insert_subset hx (Set.insert_subset (I.add_mem hy (I.mul_mem_left r hx))
      (Set.singleton_subset_iff.mpr (I.add_mem hz (I.mul_mem_left s hx))))
  exact le_antisymm (aux x y z r s) (by
    simpa using aux x (y + r * x) (z + s * x) (-r) (-s))

variable [IsLocalRing R] {x y z a b c d e h f : R}

/-- A parameter cutting out a nondegenerate binary restriction. Mixed terms
with x have been eliminated by changing the other two parameters. -/
@[expose] def Transverse (x f : R) : Prop :=
  ∃ y z a b c d : R, Ideal.span {x,y,z} = maximalIdeal R ∧
    IsUnit (det₂ a b c) ∧ f = quad x y z a b c d 0 0

/-- Complete the square in the binary block, leaving the denominator fixed. -/
theorem transverse_of_quad (gen : Ideal.span {x,y,z} = maximalIdeal R)
    (det : IsUnit (det₂ a b c)) (eq : f = quad x y z a b c d e h) :
    Transverse x f := by
  obtain ⟨w, hw⟩ := det.exists_right_inv
  let r := w * (2 * c * e - b * h)
  let s := w * (2 * a * h - b * e)
  have he : 2 * a * r + b * s = e := by
    unfold r s
    unfold det₂ at hw
    linear_combination e * hw
  have hh : b * r + 2 * c * s = h := by
    unfold r s
    unfold det₂ at hw
    linear_combination h * hw
  refine ⟨y + r * x, z + s * x, a, b, c, d - (a * r ^ 2 + b * r * s + c * s ^ 2),
    (span_translate ..).trans gen, det, ?_⟩
  rw [eq]
  unfold quad
  linear_combination -x * y * he - x * z * hh

theorem linear_expansion (gen : Ideal.span {x,y,z} = maximalIdeal R)
    {r : R} (mem : r ∈ maximalIdeal R) : ∃ d e h : R, r = d * x + e * y + h * z := by
  rw [← gen, Ideal.mem_span_insert] at mem
  obtain ⟨d, w, hw, eq⟩ := mem
  obtain ⟨e, h, rfl⟩ := Ideal.mem_span_pair.mp hw
  exact ⟨d, e, h, by rw [eq, add_assoc]⟩

/-- A remainder divisible by x in an equation of order two can be absorbed
in the mixed terms since x is a parameter. -/
theorem transverse_of_remainder (gen : Ideal.span {x,y,z} = maximalIdeal R)
    (param : x ∉ maximalIdeal R ^ 2) (det : IsUnit (det₂ a b c))
    (sq : f ∈ maximalIdeal R ^ 2) {r : R}
    (eq : f = a * y ^ 2 + b * y * z + c * z ^ 2 + x * r) :
    Transverse x f := by
  have hy : y ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have hz : z ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have mem : r ∈ maximalIdeal R := by
    have xy : x * r ∈ maximalIdeal R ^ 2 := by
      rw [eq, pow_two] at sq
      rw [pow_two]
      have rest : a * y ^ 2 + b * y * z + c * z ^ 2 ∈ maximalIdeal R * maximalIdeal R := by
        rw [pow_two, pow_two, ← mul_assoc a, ← mul_assoc c]
        exact add_mem (add_mem
          (Ideal.mul_mem_mul ((maximalIdeal R).mul_mem_left a hy) hy)
          (Ideal.mul_mem_mul ((maximalIdeal R).mul_mem_left b hy) hz))
          (Ideal.mul_mem_mul ((maximalIdeal R).mul_mem_left c hz) hz)
      simpa only [add_sub_cancel_left] using sub_mem sq rest
    exact (mem_maximalIdeal _).mpr fun u ↦
      param (((maximalIdeal R ^ 2 : Ideal R).mul_unit_mem_iff_mem u).mp xy)
  obtain ⟨d, e, h, hr⟩ := linear_expansion gen mem
  exact transverse_of_quad gen det (d := d) (e := e) (h := h) (by rw [eq, hr]; rfl)

end DoublePoint
end Surfaces.Eff
