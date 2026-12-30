/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-! # Integral bases from residue lifts and powers of a uniformizer -/

@[expose] public section
noncomputable section

open Module

open IsLocalRing

namespace Curves.DVRBasis

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {t : B} {e : ℕ}

theorem approximation (ht : Irreducible t) (S V : Submodule A B)
    (res : ∀ b : B, ∃ s ∈ V, residue B s = residue B b)
    (h : ∀ i < e, ∀ s ∈ V, t ^ i * s ∈ S) (b : B) :
    ∃ s ∈ S, b - s ∈ maximalIdeal B ^ e := by
  induction e with
  | zero => exact ⟨0, S.zero_mem, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, h'⟩ := ih (fun i hi ↦ h i (by omega))
    rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h'
    obtain ⟨r, hr⟩ := h'
    obtain ⟨v, hv, he⟩ := res r
    have hm : r - v ∈ maximalIdeal B := (residue_eq_zero_iff _).mp (by rw [map_sub, he, sub_self])
    refine ⟨s + t ^ n * v, S.add_mem hs (h n (by omega) v hv), ?_⟩
    rw [← sub_sub, hr, ← mul_sub, pow_succ]
    exact Ideal.mul_mem_mul (by rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow]
                                exact Ideal.subset_span (Set.mem_singleton _)) hm

variable [IsLocalRing A]

theorem span_eq_top [Module.Finite A B] (ht : Irreducible t) (S V : Submodule A B)
    (eq : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e)
    (res : ∀ b : B, ∃ s ∈ V, residue B s = residue B b)
    (h : ∀ i < e, ∀ s ∈ V, t ^ i * s ∈ S) : S = ⊤ := by
  refine eq_top_iff.mpr <| Submodule.le_of_le_smul_of_le_jacobson
    (Module.finite_def.mp inferInstance) (ringJacobson_eq_maximalIdeal A).ge ?_
  intro b _
  obtain ⟨s, hs, he⟩ := approximation ht S V res h b
  rw [Ideal.smul_top_eq_map, eq]
  exact Submodule.mem_sup.mpr ⟨s, hs, b - s, he, add_sub_cancel _ _⟩

variable [IsLocalHom (algebraMap A B)] {ι : Type*} (v : ι → B)

theorem residue_span (b : Basis ι (ResidueField A) (ResidueField B))
    (hv : ∀ i, residue B (v i) = b i) (x : B) :
    ∃ s ∈ Submodule.span A (Set.range v), residue B s = residue B x := by
  have hx : residue B x ∈ Submodule.span (ResidueField A) (Set.range b) := by
    rw [b.span_eq]; trivial
  generalize residue B x = z at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨_, Submodule.subset_span (Set.mem_range_self i), hv i⟩
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨a, ha, rfl⟩ := h₁
    obtain ⟨c, hc, rfl⟩ := h₂
    exact ⟨_, Submodule.add_mem _ ha hc, map_add _ _ _⟩
  | smul r z _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨c, rfl⟩ := residue_surjective r
    exact ⟨_, Submodule.smul_mem _ c ha, by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, ResidueField.algebraMap_residue]⟩

omit [IsLocalHom (algebraMap A B)] [IsLocalRing A] [IsDomain B]
  [IsDiscreteValuationRing B] in
theorem span_products (t : B) (e : ℕ) (i : ℕ) (hi : i < e)
    (s : B) (hs : s ∈ Submodule.span A (Set.range v)) :
    t ^ i * s ∈ Submodule.span A (Set.range (fun j : Fin e × ι ↦ t ^ j.1.val * v j.2)) := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨(⟨i, hi⟩, j), rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

theorem basis [Fintype ι] [Module.Finite A B] [Module.Free A B] (ht : Irreducible t)
    (eq : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e)
    (b : Basis ι (ResidueField A) (ResidueField B))
    (hd : e * Fintype.card ι = finrank A B) :
    ∃ (v : ι → B) (w : Basis (Fin e × ι) A B), ∀ j, w j = t ^ j.1.val * v j.2 := by
  choose v hv using fun i ↦ residue_surjective (b i)
  let u (j : Fin e × ι) := t ^ j.1.val * v j.2
  have he := span_eq_top ht _ _ eq (residue_span v b hv) (span_products v t e)
  have hc : Fintype.card (Fin e × ι) = finrank A B := by simpa using hd
  exact ⟨v, basisOfTopLeSpanOfCardEqFinrank u he.ge hc, fun j ↦
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank u he.ge hc) j⟩

end Curves.DVRBasis
