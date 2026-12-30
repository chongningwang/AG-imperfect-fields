/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BranchDoubleLine

/-! # A binary cubic with a distinguished linear factor -/

public section

open IsLocalRing

namespace Surfaces.Eff
namespace DoublePoint

open QuadraticTransform

universe u

variable {R : Type u} [CommRing R]

local notation "𝔪" => maximalIdeal R

section

variable [IsLocalRing R] {x y z f a b c d h : R}

theorem swap_gen (gen : Ideal.span {x,y,z} = 𝔪) : Ideal.span {y,x,z} = 𝔪 := by
  rw [← gen]
  congr 1
  ext
  simp
  tauto

theorem cycle_gen (gen : Ideal.span {x,y,z} = 𝔪) : Ideal.span {y,z,x} = 𝔪 := by
  rw [← gen]
  congr 1
  ext
  simp
  tauto

theorem replace_gen (gen : Ideal.span {x,y,z} = 𝔪) (unit : IsUnit a)
    (eq : h = b * x + c * y + a * z) : Ideal.span {x,y,h} = 𝔪 := by
  let I := Ideal.span {x,y,h}
  have mx : x ∈ I := Ideal.subset_span (by simp)
  have my : y ∈ I := Ideal.subset_span (by simp)
  have mh : h ∈ I := Ideal.subset_span (by simp)
  have mz : z ∈ I := by
    apply (I.unit_mul_mem_iff_mem unit).mp
    simpa [eq] using sub_mem mh (add_mem (I.mul_mem_left b mx) (I.mul_mem_left c my))
  apply le_antisymm
  · rw [← gen]
    have m (r : R) (hr : r ∈ ({x,y,z} : Set R)) : r ∈ Ideal.span {x,y,z} :=
      Ideal.subset_span hr
    refine Ideal.span_le.mpr (Set.insert_subset (m x (by simp))
      (Set.insert_subset (m y (by simp)) (Set.singleton_subset_iff.mpr ?_)))
    rw [eq]
    exact add_mem (add_mem (Ideal.mul_mem_left _ _ (m x (by simp)))
      (Ideal.mul_mem_left _ _ (m y (by simp)))) (Ideal.mul_mem_left _ _ (m z (by simp)))
  · rw [← gen]
    exact Ideal.span_le.mpr (Set.insert_subset mx
      (Set.insert_subset my (Set.singleton_subset_iff.mpr mz)))

theorem mul_sq_cancel (param : x ∉ 𝔪 ^ 2) (m : x * h ∈ 𝔪 ^ 2) : h ∈ 𝔪 :=
  (mem_maximalIdeal _).mpr fun u ↦ param (((𝔪 ^ 2 : Ideal R).mul_unit_mem_iff_mem u).mp m)

theorem cross_zero (no : ∀ r, ¬ Transverse r f) (gen : Ideal.span {x,y,z} = 𝔪)
    (eq : f = a * z ^ 2 + x * (d * x + b * y + h * z)) : b ∈ 𝔪 := by
  apply (mem_maximalIdeal _).mpr
  intro unit
  apply no z
  apply transverse_of_quad (cycle_gen (cycle_gen gen)) (a := d) (b := b) (c := 0)
    (d := a) (e := h) (h := 0)
  · simpa [det₂] using (unit.pow 2).neg
  · rw [eq]; unfold quad; ring

theorem diag_zero (two : IsUnit (2 : R)) (no : ∀ r, ¬ Transverse r f)
    (gen : Ideal.span {x,y,z} = 𝔪) (ua : IsUnit a)
    (eq : f = a * z ^ 2 + x * (d * x + b * y)) : d ∈ 𝔪 := by
  apply (mem_maximalIdeal _).mpr
  intro unit
  apply no y
  apply transverse_of_quad (swap_gen gen) (a := d) (b := 0) (c := a)
    (d := 0) (e := b) (h := 0)
  · have four : IsUnit (4 : R) := by
      rw [show (4 : R) = 2 * 2 by norm_num]
      exact two.mul two
    simpa [det₂] using (four.mul unit).mul ua
  · rw [eq]; unfold quad; ring

/-- Tangency and completion of the square, preserving the first two parameters. -/
theorem split_line (two : IsUnit (2 : R)) (no : ∀ r, ¬ Transverse r f)
    (gen : Ideal.span {x,y,z} = 𝔪) (ua : IsUnit a)
    (mh : h ∈ 𝔪) (eq : f = a * z ^ 2 + x * h) :
    h ∈ Ideal.span {x,z} ⊔ 𝔪 ^ 2 ∧
      ∃ w r : R, Ideal.span {x,y,w} = 𝔪 ∧ r ∈ 𝔪 ^ 2 ∧ f = a * w ^ 2 + x * r := by
  obtain ⟨d, b, c, rfl⟩ := linear_expansion gen mh
  have mb := cross_zero no gen eq
  have mx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have my : y ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have by2 : b * y ∈ 𝔪 ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul mb my
  constructor
  · refine Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_pair.mpr ⟨d,c,rfl⟩, _, by2, ?_⟩
    ring
  obtain ⟨i, hi⟩ := (two.mul ua).exists_right_inv
  let s := i * c
  let D := d - a * s ^ 2
  have g : Ideal.span {x,y,z + s * x} = 𝔪 := by
    simpa using (span_translate x y z 0 s).trans gen
  have form : f = a * (z + s * x) ^ 2 + x * (D * x + b * y) := by
    rw [eq]
    unfold D s
    linear_combination -(x * z * c) * hi
  have md := diag_zero two no g ua form
  refine ⟨_, _, g, add_mem ?_ by2, form⟩
  rw [pow_two]
  exact Ideal.mul_mem_mul md mx

end

theorem extend_pair [IsRegularLocalRing R] (dim : ringKrullDim R = 3)
    {x v : R} (mx : x ∈ 𝔪) (px : x ∉ 𝔪 ^ 2) (mv : v ∈ 𝔪)
    (ind : v ∉ Ideal.span {x} ⊔ 𝔪 ^ 2) : ∃ y : R, Ideal.span {x,y,v} = 𝔪 := by
  obtain ⟨y,z,gen⟩ := complete_parameters dim mx px
  obtain ⟨a,b,c,eq⟩ := linear_expansion gen mv
  by_cases uc : IsUnit c
  · exact ⟨y, replace_gen gen uc eq⟩
  by_cases ub : IsUnit b
  · exact ⟨z, replace_gen (swap_gen (cycle_gen (cycle_gen gen))) ub
      (b := a) (c := c) (by rw [eq]; ring)⟩
  exfalso
  apply ind
  have my : y ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have mz : z ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  rw [pow_two]
  exact Submodule.mem_sup.mpr ⟨a*x, Ideal.mem_span_singleton.mpr (dvd_mul_left _ _), _,
    add_mem (Ideal.mul_mem_mul ((mem_maximalIdeal _).mpr ub) my)
      (Ideal.mul_mem_mul ((mem_maximalIdeal _).mpr uc) mz), by rw [eq]; ring⟩

end DoublePoint
end Surfaces.Eff
