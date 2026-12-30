/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerProjection

/-! # Independent products in a free extension -/

@[expose] public section
noncomputable section

open Module

namespace Curves.PowerSpan

variable {k D C : Type*} [Field k] [CommRing D] [CommRing C]
  [Algebra k D] [Algebra k C] [Algebra D C] [IsScalarTower k D C]
  [IsDomain D] [FaithfulSMul D C]
  {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem coeff_mem (hq : 0 < q) (hl : Lifts k q C) (v : Basis ι D C) (d : ι → D)
    (hx : ∑ i, d i • v i ^ q ∈ powers k q C) (a : D) (ha : a ≠ 0)
    (hd : ∀ i, a ^ q * d i ∈ powers k q D) (i : ι) : d i ∈ powers k q D := by
  classical
  obtain ⟨g, hg⟩ := project hl (v.coord i)
  have H := project_relation hg v d hx a ha hd
  simpa [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ite_pow,
    zero_pow hq.ne'] using H

omit [FaithfulSMul D C] [IsDomain D] in
theorem sum_products (v : ι → C) (b : κ → D) (c : ι × κ → k) :
    ∑ ij : ι × κ, c ij • (b ij.2 • v ij.1) =
      ∑ i, (∑ j, c (i,j) • b j) • v i := by
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_smul, smul_assoc]

omit [Fintype ι] [Fintype κ] in
theorem independent_products [Finite ι] [Finite κ] (hq : 0 < q) (hl : Lifts k q C) (v : Basis ι D C)
    {b : κ → D} (hb : Independent k q b) (a : D) (ha : a ≠ 0)
    (hd : ∀ j, a ^ q * b j ∈ powers k q D) :
    Independent k q (fun ij : ι × κ ↦ b ij.2 • v ij.1 ^ q) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  apply independent_iff.mpr
  intro c hc ij
  rw [sum_products (fun i ↦ v i ^ q) b c] at hc
  apply independent_iff.mp hb (fun j ↦ c (ij.1, j)) _ ij.2
  apply coeff_mem hq hl v _ hc a ha _ ij.1
  intro i
  rw [Finset.mul_sum]
  exact Submodule.sum_mem _ fun j _ ↦ by
    rw [mul_smul_comm]; exact Submodule.smul_mem _ _ (hd j)

omit [FaithfulSMul D C] [IsDomain D] [Fintype κ] [Fintype ι] in
theorem product_mem_range {B : Type*} [CommRing B] [Algebra k B] (f : B →ₐ[k] D)
    (h : ∀ x : C, x ^ q ∈ ((IsScalarTower.toAlgHom k D C).comp f).range)
    (v : ι → C) (b : κ → B) (r : ℕ) (ij : ι × κ) :
    f (b ij.2) ^ r • v ij.1 ^ q ∈ ((IsScalarTower.toAlgHom k D C).comp f).range := by
  rw [Algebra.smul_def, ← map_pow f]
  exact Subalgebra.mul_mem _ ⟨b ij.2 ^ r, rfl⟩ (h _)

omit [FaithfulSMul D C] [IsDomain D] in
theorem card_le_defect {B : Type*} [CommRing B] [Algebra k B] (f : B →ₐ[k] C)
    [FiniteDimensional k (B ⧸ defect k q f)] {v : ι → C} (hv : Independent k q v)
    (h : ∀ i, v i ∈ f.range) : Fintype.card ι ≤ finrank k (B ⧸ defect k q f) := by
  choose b hb using h
  have he : v = fun i ↦ f (b i) := funext fun i ↦ (hb i).symm
  rw [he] at hv
  exact ((independent_map k q f b).mp hv).fintype_card_le_finrank

end Curves.PowerSpan
