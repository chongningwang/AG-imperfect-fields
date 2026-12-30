/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Perfect product pairings under extension of scalars -/

@[expose] public section
noncomputable section

open Module TensorProduct

namespace Curves

def PerfectProduct (k R : Type*) [Field k] [CommRing R] [Algebra k R] : Prop :=
  ∃ e : R ≃ₗ[k] Dual k R, ∀ x y, e x y = e 1 (x * y)

namespace PerfectProduct

variable {k K R S : Type*} [Field k] [Field K] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]

theorem of_functional [FiniteDimensional k R]
    (l : Dual k R) (hl : ∀ x, (∀ y, l (x * y) = 0) → x = 0) : PerfectProduct k R := by
  let f : R →ₗ[k] Dual k R :=
    { toFun := fun x ↦ l.comp (LinearMap.mulLeft k x)
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp }
  have hin : Function.Injective f := (injective_iff_map_eq_zero _).mpr
    fun x hx ↦ hl x fun y ↦ LinearMap.congr_fun hx y
  have hb : Function.Bijective f := ⟨hin,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq : finrank k (Dual k R) = finrank k R).symm).mp hin⟩
  exact ⟨LinearEquiv.ofBijective f hb, fun x y ↦ show l (x * y) = l (1 * (x * y)) by rw [one_mul]⟩

theorem field (k L : Type*) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] :
    PerfectProduct k L := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k (one_ne_zero : (1 : L) ≠ 0)
  apply of_functional l
  intro x hx
  by_contra hn
  exact hl ((mul_inv_cancel₀ hn) ▸ hx x⁻¹)

theorem congr (h : PerfectProduct k R) (i : R ≃ₐ[k] S) : PerfectProduct k S := by
  obtain ⟨e, he⟩ := h
  refine ⟨(i.symm.toLinearEquiv.trans e).trans (Dual.congr i.toLinearEquiv), fun x y ↦ ?_⟩
  change e (i.symm x) (i.symm y) = e (i.symm 1) (i.symm (x * y))
  rw [he, map_one i.symm, map_mul i.symm]

variable [Algebra k K] [Algebra K S] [IsScalarTower k K S] [FiniteDimensional k R]

theorem baseChange (h : PerfectProduct k R) (j : R →ₐ[k] S)
    (hj : IsBaseChange K j.toLinearMap) : PerfectProduct K S := by
  obtain ⟨e, he⟩ := h
  let E := (hj.equiv.symm.trans (e.baseChange k K _ _)).trans hj.toDualBaseChange
  have hE (x y : R) : E (j x) (j y) = algebraMap k K (e x y) := by
    change E (j.toLinearMap x) (j.toLinearMap y) = _
    simp only [E, LinearEquiv.trans_apply, hj.equiv_symm_apply, LinearEquiv.baseChange_tmul,
      hj.toDualBaseChange_tmul, one_mul]
  refine ⟨E, fun x y ↦ ?_⟩
  induction x using hj.inductionOn with
  | add a b ha hb => simp [add_mul, ha, hb]
  | smul a b hb => simp [hb]
  | tmul a =>
    induction y using hj.inductionOn with
    | add b c hb hc => simp only [map_add, mul_add, hb, hc]
    | smul b c hc => simp only [map_smul, mul_smul_comm, hc]
    | tmul b =>
      change E (j a) (j b) = E 1 (j a * j b)
      rw [hE, he, ← hE, map_one, map_mul]

theorem tensor (h : PerfectProduct k R) : PerfectProduct K (K ⊗[k] R) := by
  apply h.baseChange Algebra.TensorProduct.includeRight
  exact IsBaseChange.of_equiv (LinearEquiv.refl K _) (fun _ ↦ rfl)

end PerfectProduct

end Curves
