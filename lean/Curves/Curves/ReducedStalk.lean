/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.LayerRegular
public import Curves.LayerDescent
public import Curves.SingletonModule

/-! # Stalks of the layers on the reduction -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

open Scheme.IdealSheafData

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules

variable {T : Scheme.{u}}

theorem stalk_inverse {M N : T.Modules} (e : M ≅ N) (x : T) :
    Function.LeftInverse (stalkMap e.inv x) (stalkMap e.hom x) := by
  intro z
  obtain ⟨U, hx, s, rfl⟩ := M.presheaf.exists_germ_eq z
  rw [stalkMap_germ, stalkMap_germ]
  have h := congrArg (fun φ ↦ Hom.app φ U s) e.hom_inv_id
  exact congrArg (M.presheaf.germ U x hx) h

def stalkEquiv {M N : T.Modules} (e : M ≅ N) (x : T) :
    M.presheaf.stalk x ≃ₗ[T.presheaf.stalk x] N.presheaf.stalk x :=
  { stalkMap e.hom x with
    invFun := stalkMap e.inv x
    left_inv := stalk_inverse e x
    right_inv := stalk_inverse e.symm x }

variable (T : Scheme.{u}) [IrreducibleSpace T] (x : T.nilradical.subscheme) (j : ℕ)

def reducedStalk :
    let i := T.nilradical.subschemeι
    letI := Module.compHom ((reducedLayer T j).presheaf.stalk x) (i.stalkMap x).hom
    (reducedLayer T j).presheaf.stalk x ≃ₗ[T.presheaf.stalk (i x)] Piece T (i x) j := by
  let i := T.nilradical.subschemeι
  let _ := Module.compHom ((reducedLayer T j).presheaf.stalk x) (i.stalkMap x).hom
  exact (Modification.directStalk i x (reducedLayer T j) (fun _ h ↦ i.injective h)).symm.trans
    ((stalkEquiv (layerIso T j) (i x)).symm.trans (layerStalk T (i x) j))

theorem reduced_regular (b : T.nilradical.subscheme.presheaf.stalk x) (hb : b ≠ 0) :
    IsSMulRegular ((reducedLayer T j).presheaf.stalk x) b := by
  let i := T.nilradical.subschemeι
  let _ := Module.compHom ((reducedLayer T j).presheaf.stalk x) (i.stalkMap x).hom
  obtain ⟨a, rfl⟩ := i.stalkMap_surjective x b
  have ha : a ∉ contracted T (i x) 1 := by
    have hk := i.ker_stalkMap_of_isClosedImmersion x
    rw [show i.ker = T.nilradical from ker_subschemeι _] at hk
    rw [← filtration_stalk, filtration_one, ← hk]
    exact hb
  intro z w h
  change a • z = a • w at h
  apply (reducedStalk T x j).injective
  apply piece_regular T (i x) j a ha
  exact ((reducedStalk T x j).map_smul a z).symm.trans
    ((congrArg (reducedStalk T x j) h).trans ((reducedStalk T x j).map_smul a w))

theorem reduced_torsionFree : Module.IsTorsionFree (T.nilradical.subscheme.presheaf.stalk x)
    ((reducedLayer T j).presheaf.stalk x) := by
  constructor
  intro a ha
  exact reduced_regular T x j a ha.ne_zero

end Curves.GenericFiltration
