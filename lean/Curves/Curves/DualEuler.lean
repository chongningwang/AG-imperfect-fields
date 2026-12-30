/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.DualLength
public import Curves.DualStalk
public import Curves.CokernelStalk

/-! # Invariance of the sum of Euler characteristics under equal-rank modifications -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

variable {X : Scheme.{u}}

theorem app_injective_of_mono {E F : X.Modules} (φ : E ⟶ F) [Mono φ] (U : X.Opens) :
    Function.Injective (φ.app U) :=
  (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor U).map_mono φ)

theorem mono_of_stalkMap_injective {E F : X.Modules} (φ : E ⟶ F)
    (hi : ∀ x, Function.Injective (stalkMap φ x)) : Mono φ := by
  constructor
  intro Z g h he
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  apply TopCat.Presheaf.section_ext ⟨E.presheaf, E.isSheaf⟩ U
  intro x hx
  apply hi x
  rw [stalkMap_germ, stalkMap_germ]
  exact congrArg (F.presheaf.germ U x hx) (congrArg (fun p ↦ Hom.app p U s) he)

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k]
  (E F : FiniteLocallyFreeSheaf X) (φ : E.obj ⟶ F.obj) [Mono φ]
  (hr : E.rank (genericPoint X) = F.rank (genericPoint X))

include k hr in
/-- The dual of an equal-rank inclusion is injective on stalks, and the two sheaf
cokernels have the same length at each point. -/
theorem dualMorphism_stalk_length (x : X) :
    Function.Injective (stalkMap (dualMorphism E F φ) x) ∧
    Module.length (X.presheaf.stalk x)
      ((cokernel (dualMorphism E F φ) : X.Modules).presheaf.stalk x) =
    Module.length (X.presheaf.stalk x) ((cokernel φ : X.Modules).presheaf.stalk x) := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, Nat.cast_one]
    exact (TauCeti.coheight_le_topologicalKrullDim x).trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have := Scheme.IsCurveOver.isNoetherian k X
  obtain ⟨_, _⟩ := finite_free_stalk E.property x
  obtain ⟨_, _⟩ := finite_free_stalk F.property x
  obtain ⟨e, d, h⟩ := exists_dualMorphism_stalk E F φ x
  have hc := cokernel_comparison _ _ e d h
  have hd := dual_injective_length (stalkMap φ x)
    (stalkMap_injective φ (app_injective_of_mono φ) x) (by
      rw [finrank_stalk_eq_rank, finrank_stalk_eq_rank]
      exact (E.rank.apply_eq_of_preconnectedSpace x _).trans
        (hr.trans (F.rank.apply_eq_of_preconnectedSpace _ x)))
  refine ⟨hc.1.mpr hd.1, ?_⟩
  have hqc (B : FiniteLocallyFreeSheaf X) : B.obj.IsQuasicoherent := inferInstance
  have := hqc E.dual
  have := hqc F.dual
  exact (cokernelStalkEquiv (dualMorphism E F φ) x).length_eq.trans
    (hc.2.trans (hd.2.trans (cokernelStalkEquiv φ x).length_eq.symm))

variable [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]

include k φ hr in
/-- Replacing a vector bundle by an equal-rank subsheaf which is a vector bundle
preserves the sum of the Euler characteristics of the bundle and its dual. -/
theorem euler_add_dual_of_mono :
    eulerCharBelow k X E.obj 2 + eulerCharBelow k X E.dual.obj 2 =
      eulerCharBelow k X F.obj 2 + eulerCharBelow k X F.dual.obj 2 := by
  have hm : Mono (dualMorphism E F φ) :=
    mono_of_stalkMap_injective _ fun x ↦ (dualMorphism_stalk_length k E F φ hr x).1
  have hqc (B : FiniteLocallyFreeSheaf X) : B.obj.IsQuasicoherent := inferInstance
  have hft (B : FiniteLocallyFreeSheaf X) : B.obj.IsFiniteType := inferInstance
  have := hqc E.dual
  have := hqc F.dual
  have := hft E.dual
  have := hft F.dual
  have h := generic_bijective E F φ (app_injective_of_mono φ) hr
  have hd := generic_bijective F.dual E.dual (dualMorphism E F φ)
    (app_injective_of_mono _) (by rw [rank_dual, rank_dual, hr])
  have he : eulerCharBelow k X E.dual.obj 2 - eulerCharBelow k X F.dual.obj 2 =
      eulerCharBelow k X F.obj 2 - eulerCharBelow k X E.obj 2 := by
    rw [eulerCharBelow_sub_eq_cokernel_length k (dualMorphism E F φ)
        (cokernel_stalk_zero _ _ hd.2),
      eulerCharBelow_sub_eq_cokernel_length k φ (cokernel_stalk_zero _ _ h.2)]
    exact finsum_congr fun x ↦ by rw [(dualMorphism_stalk_length k E F φ hr x.val).2]
  omega

end Curves
