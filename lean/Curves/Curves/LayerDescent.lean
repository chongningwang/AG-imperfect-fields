/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.LayerStalk
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-! # Descent of the coherent layers to the reduced curve -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

open Scheme.IdealSheafData

open AlgebraicGeometry.Scheme.Modules

variable {T : Scheme.{u}}

theorem annihilator_of_stalk (I : T.IdealSheafData) (M : T.Modules)
    (h : ∀ (x : T) (a : T.presheaf.stalk x), a ∈ I.stalkIdeal x →
      ∀ z : M.presheaf.stalk x, a • z = 0) (U : T.affineOpens) :
    I.ideal U ≤ Module.annihilator Γ(T, U) Γ(M, U) := by
  intro a ha
  refine Module.mem_annihilator.mpr fun z ↦ ?_
  apply TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩
  intro x hx
  erw [M.germ_smul, map_zero]
  apply h
  rw [I.stalkIdeal_eq_map U x hx]
  exact Ideal.mem_map_of_mem _ ha

theorem descent_of_stalk (I : T.IdealSheafData) (M : T.Modules) [M.IsQuasicoherent]
    (h : ∀ (x : T) (a : T.presheaf.stalk x), a ∈ I.stalkIdeal x →
      ∀ z : M.presheaf.stalk x, a • z = 0) :
    IsIso ((pullbackPushforwardAdjunction I.subschemeι).unit.app M) := by
  apply isIso_unit_app_of_ker_ideal_le_annihilator
  rw [ker_subschemeι]
  exact annihilator_of_stalk I M h

variable (T : Scheme.{u}) [IrreducibleSpace T] (j : ℕ)

abbrev reducedLayer := (pullback T.nilradical.subschemeι).obj (layer T j)

theorem layer_descent :
    IsIso ((pullbackPushforwardAdjunction T.nilradical.subschemeι).unit.app (layer T j)) :=
  descent_of_stalk _ _ fun x ↦ layer_annihilated T x j

def layerIso :
    layer T j ≅ (pushforward T.nilradical.subschemeι).obj (reducedLayer T j) :=
  let _ := layer_descent T j
  asIso ((pullbackPushforwardAdjunction T.nilradical.subschemeι).unit.app (layer T j))

theorem reducedLayer_coherent [IsLocallyNoetherian T] :
    (reducedLayer T j).IsQuasicoherent ∧ (reducedLayer T j).IsFiniteType := by
  obtain ⟨hq, hf⟩ := layer_coherent T j
  exact ⟨inferInstance, inferInstance⟩

end Curves.GenericFiltration
