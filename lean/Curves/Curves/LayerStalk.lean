/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.IdealStalk

/-! # Stalks of the coherent filtration quotients -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

open Scheme.IdealSheafData

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules

variable {T : Scheme.{u}} {I J : T.IdealSheafData} (h : I ≤ J) (x : T)

theorem idealGerm_inclusion (z : I.sheaf.presheaf.stalk x) :
    idealGerm J x (stalkMap (idealInclusion h) x z) = idealGerm I x z := by
  obtain ⟨U, hu, s, rfl⟩ := I.sheaf.presheaf.exists_germ_eq z
  rw [stalkMap_germ, idealGerm_apply, idealGerm_apply]
  have he := congrArg (fun f ↦ Hom.app f U s) (idealInclusion_ι h)
  exact congrArg (T.presheaf.germ U x hu) he

variable (T : Scheme.{u}) [IrreducibleSpace T] (x : T) (j : ℕ)

def filtrationStalk :
    (filtration T j).sheaf.presheaf.stalk x ≃ₗ[T.presheaf.stalk x] contracted T x j :=
  (idealStalk _ x).trans (LinearEquiv.ofEq _ _ (filtration_stalk T x j))

theorem filtrationStalk_val (z : (filtration T j).sheaf.presheaf.stalk x) :
    (filtrationStalk T x j z).val = idealGerm (filtration T j) x z := by
  simp [filtrationStalk, idealStalk]

theorem map_inclusion_range :
    (LinearMap.range (stalkMap (idealInclusion (filtration_anti T (Nat.le_succ j))) x)).map
      (filtrationStalk T x j).toLinearMap = next T x j := by
  let i := idealInclusion (filtration_anti T (Nat.le_succ j))
  have hv (z : (filtration T (j + 1)).sheaf.presheaf.stalk x) :
      (filtrationStalk T x j (stalkMap i x z)).val = (filtrationStalk T x (j + 1) z).val := by
    rw [filtrationStalk_val, filtrationStalk_val]
    exact idealGerm_inclusion _ x z
  ext b
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    change (filtrationStalk T x j (stalkMap i x z)).val ∈ contracted T x (j + 1)
    rw [hv]
    exact Subtype.property _
  · intro hb
    obtain ⟨z, hz⟩ := (filtrationStalk T x (j + 1)).surjective ⟨b.val, hb⟩
    exact ⟨_, ⟨z, rfl⟩, Subtype.ext ((hv z).trans (congrArg Subtype.val hz))⟩

def layerStalk : (layer T j).presheaf.stalk x ≃ₗ[T.presheaf.stalk x] Piece T x j :=
  (cokernelStalkEquiv _ x).trans (Submodule.Quotient.equiv _ _ (filtrationStalk T x j)
    (map_inclusion_range T x j))

theorem layer_annihilated (a : T.presheaf.stalk x) (ha : a ∈ T.nilradical.stalkIdeal x)
    (z : (layer T j).presheaf.stalk x) : a • z = 0 := by
  rw [← filtration_one, filtration_stalk] at ha
  apply (layerStalk T x j).injective
  rw [LinearEquiv.map_smul, map_zero]
  exact annihilates T x j a ha _

theorem layer_generic_length [IsLocallyNoetherian T] :
    Module.length (genericRing T) ((layer T j).presheaf.stalk (genericPoint T)) = pieceRank T j :=
  (layerStalk T (genericPoint T) j).length_eq.trans (length_fibre T j)

end Curves.GenericFiltration
