/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryRestriction

/-! # Detecting a double line by binary restrictions -/

public section

open IsLocalRing

namespace Surfaces.Eff

namespace DoublePoint

variable {R : Type*} [CommRing R] [IsLocalRing R]
    {x y z f a b c d e h : R}

local notation "𝔪" => maximalIdeal R

/-- Rank one in coordinates, without a coefficient field. -/
@[expose] def DoubleLine (f : R) : Prop :=
  ∃ x y z a : R, Ideal.span {x,y,z} = 𝔪 ∧ IsUnit a ∧ f - a * z ^ 2 ∈ 𝔪 ^ 3

theorem quadratic_expansion (gen : Ideal.span {x,y,z} = 𝔪) (sq : f ∈ 𝔪 ^ 2) :
    ∃ a b c d e h : R, f = quad x y z a b c d e h := by
  rw [pow_two] at sq
  have m : f ∈ 𝔪 * Ideal.span {x,y,z} := by rwa [gen]
  rw [Ideal.span_insert, Ideal.span_insert y, Ideal.mul_sup, Ideal.mul_sup] at m
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hq
  obtain ⟨r, mr, rfl⟩ := Ideal.mem_mul_span_singleton.mp hp
  obtain ⟨s, ms, rfl⟩ := Ideal.mem_mul_span_singleton.mp hv
  obtain ⟨t, mt, rfl⟩ := Ideal.mem_mul_span_singleton.mp hw
  obtain ⟨d, e, h, rfl⟩ := linear_expansion gen mr
  obtain ⟨l, a, i, rfl⟩ := linear_expansion gen ms
  obtain ⟨j, b, c, rfl⟩ := linear_expansion gen mt
  exact ⟨a, i + b, c, d, e + l, h + j, by unfold quad; ring⟩

private theorem minor (no : ∀ u, ¬ Transverse u f)
    (gen : Ideal.span {x,y,z} = 𝔪) (eq : f = quad x y z a b c d e h) :
    det₂ a b c ∈ 𝔪 :=
  (mem_maximalIdeal _).mpr fun unit ↦ no x (transverse_of_quad gen unit eq)

private theorem cross_mem (ma : a ∈ 𝔪) (det : det₂ a b c ∈ 𝔪) : b ∈ 𝔪 := by
  have m : b ^ 2 ∈ 𝔪 := by
    simpa [det₂] using sub_mem ((𝔪).mul_mem_right c ((𝔪).mul_mem_left 4 ma)) det
  exact (Ideal.IsPrime.mem_of_pow_mem inferInstance 2 m)

private theorem rotate (gen : Ideal.span {x,y,z} = 𝔪) :
    Ideal.span {y,z,x} = 𝔪 := by
  rw [← gen]
  congr 1
  ext
  simp
  tauto

omit [IsLocalRing R] in
private theorem rotated (eq : f = quad x y z a b c d e h) :
    f = quad y z x c h d a b e := by rw [eq]; unfold quad; ring

private theorem cubic {r s t : R} (hr : r ∈ 𝔪) (hs : s ∈ 𝔪) (ht : t ∈ 𝔪) :
    r * s * t ∈ 𝔪 ^ 3 := by
  rw [pow_succ, pow_two]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hr hs) ht

private theorem pivot (two : IsUnit (2 : R)) (no : ∀ u, ¬ Transverse u f)
    (gen : Ideal.span {x,y,z} = 𝔪) (eq : f = quad x y z a b c d e h)
    (unit : IsUnit c) : DoubleLine f := by
  obtain ⟨w, hw⟩ := (two.mul unit).exists_right_inv
  let r := w * h
  let s := w * b
  let v := z + r * x + s * y
  let A := a - c * s ^ 2
  let D := d - c * r ^ 2
  let E := e - 2 * c * r * s
  have gv : Ideal.span {x,y,v} = 𝔪 := by
    have g : Ideal.span {x,y,z + r * x} = 𝔪 := by
      simpa using (span_translate x y z 0 r).trans gen
    have g' : Ideal.span {y,v,x} = 𝔪 := by
      simpa [v] using (span_translate y (z + r * x) x s 0).trans (rotate g)
    exact rotate (rotate g')
  have form : f = quad x y v A 0 c D E 0 := by
    rw [eq]
    unfold quad v A D E r s
    linear_combination -(h * x * z + b * y * z) * hw
  have left {u : R} (m : det₂ u 0 c ∈ 𝔪) : u ∈ 𝔪 := by
    have four : IsUnit (4 : R) := by
      rw [show (4 : R) = 2 * 2 by norm_num]
      exact two.mul two
    apply ((𝔪).unit_mul_mem_iff_mem four).mp
    apply ((𝔪).mul_unit_mem_iff_mem unit).mp
    simpa [det₂] using m
  have ma := left (minor no gv form)
  have md : D ∈ 𝔪 := left (by
    rw [show det₂ D 0 c = det₂ c 0 D by unfold det₂; ring]
    exact minor no (rotate gv) (rotated form))
  have me := cross_mem md (minor no (rotate (rotate gv)) (rotated (rotated form)))
  have mx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have my : y ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  refine ⟨x, y, v, c, gv, unit, ?_⟩
  rw [form]
  convert add_mem (add_mem (cubic ma my my) (cubic md mx mx)) (cubic me mx my) using 1
  unfold quad
  ring

/-- In odd characteristic the absence of a nondegenerate binary
restriction forces a nonzero ternary quadratic to be a unit times a square. -/
theorem double_line_of_no_transverse (two : IsUnit (2 : R))
    (gen : Ideal.span {x,y,z} = 𝔪) (sq : f ∈ 𝔪 ^ 2) (order : f ∉ 𝔪 ^ 3)
    (no : ∀ u, ¬ Transverse u f) : DoubleLine f := by
  obtain ⟨a, b, c, d, e, h, eq⟩ := quadratic_expansion gen sq
  by_cases uc : IsUnit c
  · exact pivot two no gen eq uc
  by_cases ud : IsUnit d
  · exact pivot two no (rotate gen) (rotated eq) ud
  by_cases ua : IsUnit a
  · exact pivot two no (rotate (rotate gen)) (rotated (rotated eq)) ua
  have ma := (mem_maximalIdeal _).mpr ua
  have mc := (mem_maximalIdeal _).mpr uc
  have md := (mem_maximalIdeal _).mpr ud
  have mb := cross_mem ma (minor no gen eq)
  have mh := cross_mem mc (minor no (rotate gen) (rotated eq))
  have me := cross_mem md (minor no (rotate (rotate gen)) (rotated (rotated eq)))
  have mx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have my : y ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have mz : z ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  exfalso
  apply order
  rw [eq]
  convert add_mem (add_mem (add_mem (cubic ma my my) (cubic mb my mz)) (cubic mc mz mz))
    (add_mem (add_mem (cubic md mx mx) (cubic me mx my)) (cubic mh mx mz)) using 1
  unfold quad
  ring

end DoublePoint
end Surfaces.Eff
