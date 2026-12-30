/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.QuadraticChart
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Constants modulo an ideal of a local algebra -/

@[expose] public section

open IsLocalRing

namespace Curves

variable (k : Type*) [Field k] {B : Type*} [CommRing B] [Algebra k B] (I : Ideal B)

def constantMod : Subalgebra k B := (⊥ : Subalgebra k (B ⧸ I)).comap (Ideal.Quotient.mkₐ k I)

theorem mem_constantMod {x : B} :
    x ∈ constantMod k I ↔ ∃ c : k, x - algebraMap k B c ∈ I := by
  rw [constantMod, Subalgebra.mem_comap, Algebra.mem_bot]
  simp only [Set.mem_range, ← Ideal.Quotient.eq, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.mk_algebraMap, eq_comm]

theorem constantMod_mem {x : B} (hx : x ∈ I) : x ∈ constantMod k I := by
  exact (mem_constantMod k I).mpr ⟨0, by simpa using hx⟩

theorem constantMod_division : DivisionClosed (constantMod k I) := by
  intro x y hu hx hxy
  by_cases hi : I = ⊤
  · exact constantMod_mem k I (by rw [hi]; trivial)
  obtain ⟨a, ha⟩ := (mem_constantMod k I).mp hx
  obtain ⟨b, hb⟩ := (mem_constantMod k I).mp hxy
  have hn : a ≠ 0 := by
    intro he
    rw [he, map_zero, sub_zero] at ha
    exact hi (Ideal.eq_top_of_isUnit_mem I ha hu)
  apply (mem_constantMod k I).mpr
  refine ⟨b / a, ?_⟩
  have h := I.sub_mem hb (I.mul_mem_right y ha)
  have he : algebraMap k B a * (y - algebraMap k B (b / a)) =
      x * y - algebraMap k B b - (x - algebraMap k B a) * y := by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hn]
    ring
  rw [← he] at h
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul] using
    I.mul_mem_left (algebraMap k B a⁻¹) h

variable [IsLocalRing B]

theorem constantMod_maximal (hi : I ≤ maximalIdeal B) (h : ∀ x, x ∈ constantMod k I) :
    maximalIdeal B = I := by
  apply le_antisymm _ hi
  intro x hx
  obtain ⟨a, ha⟩ := (mem_constantMod k I).mp (h x)
  have he := (maximalIdeal B).sub_mem hx (hi ha)
  rw [sub_sub_cancel] at he
  have hz : a = 0 := by
    by_contra hn
    exact he ((isUnit_iff_ne_zero.mpr hn).map (algebraMap k B))
  simpa [hz] using ha

theorem constantMod_degree (hi : I ≤ maximalIdeal B) (h : ∀ x, x ∈ constantMod k I) :
    Module.finrank k (ResidueField B) = 1 := by
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨(algebraMap k _).injective, ?_⟩
  intro b
  obtain ⟨x, rfl⟩ := residue_surjective b
  obtain ⟨a, ha⟩ := (mem_constantMod k I).mp (h x)
  exact ⟨a, (Ideal.Quotient.eq.mpr (hi ha)).symm⟩

end Curves
