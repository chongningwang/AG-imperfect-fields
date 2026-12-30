/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CubicCoordinates

/-! # Normal forms after a double-line transform -/

public section

open IsLocalRing

namespace Surfaces.Eff
namespace DoublePoint

open QuadraticTransform

universe u

variable {R : Type u} [CommRing R]

local notation "𝔪" => maximalIdeal R

variable [IsLocalRing R] {x y z f a b c d e r : R}

/-- The denominator x is distinguished. The coefficient of x y² is a unit. -/
@[expose] def Persistent (x f : R) : Prop :=
  ∃ y z a b d r : R, Ideal.span {x,y,z} = 𝔪 ∧ IsUnit a ∧ IsUnit b ∧
    r ∈ 𝔪 ^ 4 ∧ f = a * z ^ 2 + x * (b * y ^ 2 + d * x ^ 2) + r

/-- The cubic vanishes or has a triple root. Retain the factor x in the error. -/
@[expose] def Triple (x f : R) : Prop :=
  ∃ y z a d r : R, Ideal.span {x,y,z} = 𝔪 ∧ IsUnit a ∧
    r ∈ 𝔪 ^ 3 ∧ f = a * z ^ 2 + x * (d * x ^ 2 + r)

theorem unit_add_small (ua : IsUnit a) (m : b ∈ 𝔪) : IsUnit (a+b) := by
  by_contra bad
  apply (mem_maximalIdeal _).mp (show a ∈ 𝔪 by
    simpa using sub_mem ((mem_maximalIdeal _).mpr bad) m) ua

theorem mem_three (mx : x ∈ 𝔪) (my : y ∈ 𝔪) (mz : z ∈ 𝔪) : x * y * z ∈ 𝔪 ^ 3 := by
  rw [pow_succ, pow_two]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul mx my) mz

theorem mem_four (mx : x ∈ 𝔪) (mr : r ∈ 𝔪 ^ 3) : x * r ∈ 𝔪 ^ 4 := by
  rw [pow_succ']
  exact Ideal.mul_mem_mul mx mr

/-- Complete the square in y when the residual binary quadratic has a unit pivot. -/
theorem persistent_form (two : IsUnit (2 : R)) (gen : Ideal.span {x,y,z} = 𝔪)
    (ua : IsUnit a) (ub : IsUnit b) (mr : r ∈ 𝔪 ^ 4)
    (eq : f = a * z ^ 2 + x * (b * y ^ 2 + e * x * y + d * x ^ 2) + r) :
    Persistent x f := by
  obtain ⟨i, hi⟩ := (two.mul ub).exists_right_inv
  refine ⟨y + i * e * x, z, a, b, d - b * (i * e) ^ 2, r, ?_, ua, ub, mr, ?_⟩
  · simpa using (span_translate x y z (i * e) 0).trans gen
  rw [eq]
  linear_combination -(e * x ^ 2 * y) * hi

theorem cubic_cases (two : IsUnit (2 : R)) (gen : Ideal.span {x,y,z} = 𝔪)
    (ua : IsUnit a) (mr : r ∈ 𝔪 ^ 3)
    (eq : f = a * z ^ 2 + x * (b * y ^ 2 + e * x * y + d * x ^ 2 + r)) :
    (∃ w, Persistent w f) ∨ Triple x f := by
  have mx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have my : y ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  by_cases ub : IsUnit b
  · exact .inl ⟨x, persistent_form two gen ua ub (mem_four mx mr)
      (e := e) (d := d) (by rw [eq]; ring)⟩
  have m : b * y ^ 2 + r ∈ 𝔪 ^ 3 := add_mem
    (by simpa [pow_two, mul_assoc] using mem_three ((mem_maximalIdeal _).mpr ub) my my) mr
  by_cases ue : IsUnit e
  · have g : Ideal.span {x,z,d * x + 0 * z + e * y} = 𝔪 :=
      replace_gen (swap_gen (cycle_gen (cycle_gen gen))) ue rfl
    refine .inl ⟨_, x, z, a, 1, 0, _, cycle_gen (cycle_gen g), ua, isUnit_one,
      mem_four mx m, ?_⟩
    rw [eq]; ring
  refine .inr ⟨y,z,a,d,_,gen,ua,add_mem m (mem_three ((mem_maximalIdeal _).mpr ue) mx my), ?_⟩
  rw [eq]; ring

/-- Remove the terms involving the square coordinate from the cubic. -/
theorem factored_cases (two : IsUnit (2 : R)) (gen : Ideal.span {x,y,z} = 𝔪)
    (ua : IsUnit a) (mr : r ∈ 𝔪 ^ 2) (eq : f = a * z ^ 2 + x * r) :
    (∃ w, Persistent w f) ∨ Triple x f := by
  obtain ⟨b,h,c,d,e,j,er⟩ := quadratic_expansion gen mr
  have mx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have my : y ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have unit := unit_add_small ua ((𝔪).mul_mem_right c mx)
  obtain ⟨i,hi⟩ := (two.mul unit).exists_right_inv
  let s := i * (j * x + h * y)
  have ms : s ∈ 𝔪 := (𝔪).mul_mem_left _ (add_mem ((𝔪).mul_mem_left _ mx)
    ((𝔪).mul_mem_left _ my))
  have g : Ideal.span {x,y,z + s * x} = 𝔪 := by
    simpa using (span_translate x y z 0 s).trans gen
  refine cubic_cases two g unit (b := b) (e := e) (d := d)
    ((𝔪 ^ 3 : Ideal R).mul_mem_left (-(a+x*c)) (mem_three mx ms ms)) ?_
  rw [eq, er]
  unfold quad s
  linear_combination -(x*z*(j*x+h*y)) * hi

end DoublePoint
end Surfaces.Eff
