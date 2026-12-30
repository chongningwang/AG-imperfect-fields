/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.CokernelStalk
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # Generic injectivity for torsion-free sheaves -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open scoped nonZeroDivisors

universe u

namespace Curves

variable {X : Scheme.{u}} [IsIntegral X] (M : X.Modules)
  (ht : ∀ x : X, Module.IsTorsionFree (X.presheaf.stalk x) (M.presheaf.stalk x))

include ht

theorem regular_sections {U : X.Opens} (a : Γ(X, U)) (ha : a ≠ 0) :
    IsSMulRegular Γ(M, U) a := by
  intro s t h
  change a • s = a • t at h
  apply TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U
  intro x hx
  have := ht x
  have hn : X.presheaf.germ U x hx a ≠ 0 :=
    fun he ↦ ha (germ_injective_of_isIntegral X x hx (he.trans (map_zero _).symm))
  apply smul_right_injective _ hn
  exact (M.germ_smul x U hx a s).symm.trans
    ((congrArg (M.presheaf.germ U x hx) h).trans (M.germ_smul x U hx a t))

variable [M.IsQuasicoherent]

theorem torsionFree_germ {U : X.Opens} (hu : IsAffineOpen U) (x : U) :
    Function.Injective (M.presheaf.germ U x.val x.property) := by
  let p := (hu.primeIdealOf x).asIdeal
  have := M.isLocalizedModule_germₗ x hu
  intro a b he
  rw [← germₗ_apply, ← germₗ_apply] at he
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists p.primeCompl (M.germₗ x)).mp he
  exact regular_sections M ht s.val (fun hz ↦ s.property
    (show s.val ∈ p by rw [hz]; exact p.zero_mem)) hs

theorem torsionFree_generic {U : X.Opens} (hx : genericPoint X ∈ U) :
    Function.Injective (M.presheaf.germ U (genericPoint X) hx) := by
  intro s t h
  apply TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U
  intro y hy
  obtain ⟨V, hv, hV, hle⟩ := exists_isAffineOpen_mem_and_subset hy
  let i : V ⟶ U := homOfLE hle
  have hg := (genericPoint_specializes y).mem_open V.isOpen hV
  rw [← M.presheaf.germ_res_apply i y hV, ← M.presheaf.germ_res_apply i y hV]
  apply congrArg
  apply torsionFree_germ M ht hv ⟨_, hg⟩
  exact (M.presheaf.germ_res_apply i _ hg s).trans
    (h.trans (M.presheaf.germ_res_apply i _ hg t).symm)

theorem mono_of_generic {N : X.Modules} (φ : M ⟶ N)
    (hi : Function.Injective (stalkMap φ (genericPoint X))) : Mono φ := by
  constructor
  intro Z g h he
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  by_cases hu : genericPoint X ∈ U
  · apply torsionFree_generic M ht hu
    apply hi
    erw [stalkMap_germ, stalkMap_germ]
    exact congrArg (N.presheaf.germ U _ hu) (congrArg (fun p ↦ Hom.app p U s) he)
  · apply TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U
    exact fun y hy ↦ (hu ((genericPoint_specializes y).mem_open U.isOpen hy)).elim

end Curves
