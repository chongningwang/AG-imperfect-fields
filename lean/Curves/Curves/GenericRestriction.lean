/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.Subbundle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images

/-! # Restriction of a module to the generic point -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open scoped nonZeroDivisors

universe u

namespace Curves.TorsionFreeQuotient

variable {X : Scheme.{u}} [IsIntegral X] (M : X.Modules)

abbrev genericImageTarget :=
  (pushforward (fromSpecFunctionField X)).obj ((pullback (fromSpecFunctionField X)).obj M)

def restriction : M ⟶ genericImageTarget M :=
  (pullbackPushforwardAdjunction (fromSpecFunctionField X)).unit.app M

variable {U : X.Opens} [Nonempty U]

theorem generic_fraction (hu : IsAffineOpen U) :
    let f := fromSpecFunctionField X
    let _ := (f.app U).hom.toAlgebra
    IsFractionRing Γ(X, U) Γ(Spec X.functionField, f ⁻¹ᵁ U) := by
  intro f _
  have := functionField_isFractionRing_of_isAffineOpen X U hu
  let a : Γ(Spec X.functionField, f ⁻¹ᵁ U) ≅ X.functionField :=
    ((Spec X.functionField).presheaf.mapIso
      (eqToIso (fromSpecFunctionField_preimage U)).op).symm ≪≫ Scheme.ΓSpecIso X.functionField
  have h : f.app U ≫ a.hom = X.germToFunctionField U := by
    unfold f a
    rw [fromSpecFunctionField_app]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
    rw [← Functor.map_comp_assoc,
      Subsingleton.elim ((homOfLE le_top).op ≫
        (eqToIso (fromSpecFunctionField_preimage U)).op.inv) (𝟙 _)]
    simp
  let e : Γ(Spec X.functionField, f ⁻¹ᵁ U) ≃ₐ[Γ(X, U)] X.functionField :=
    { a.commRingCatIsoToRingEquiv with
      commutes' := fun r ↦ ConcreteCategory.congr_hom h r }
  exact IsFractionRing.of_algEquiv e.symm

theorem generic_affine :
    IsAffineOpen (fromSpecFunctionField X ⁻¹ᵁ U) := by
  rw [fromSpecFunctionField_preimage]
  exact isAffineOpen_top _

variable [M.IsQuasicoherent]

theorem restriction_zero_iff (hu : IsAffineOpen U) (s : Γ(M, U)) :
    (restriction M).app U s = 0 ↔ ∃ a : Γ(X, U), a ≠ 0 ∧ a • s = 0 := by
  let f := fromSpecFunctionField X
  let _ := (f.app U).hom.toAlgebra
  let B := Γ(Spec X.functionField, f ⁻¹ᵁ U)
  have : IsFractionRing Γ(X, U) B := generic_fraction hu
  let g := TensorProduct.mk Γ(X, U) B Γ(M, U) 1
  have hg : IsBaseChange B g := IsBaseChange.of_equiv (LinearEquiv.refl B _) (fun _ ↦ rfl)
  have := (isLocalizedModule_iff_isBaseChange (Γ(X, U))⁰ B g).mpr hg
  have eq : (restriction M).app U s = 0 ↔ g s = 0 := by
    have h : (restriction M).app U s = 0 ↔ f.pullbackSections M U s = 0 := by
      rw [Scheme.Hom.pullbackSections_apply]
      rfl
    rw [h]
    rw [← f.pullbackSectionsEquiv_one_tmul M hu generic_affine]
    exact (f.pullbackSectionsEquiv M hu generic_affine).map_eq_zero_iff
  rw [eq, ← map_zero g, IsLocalizedModule.eq_iff_exists (Γ(X, U))⁰ g]
  simp [mem_nonZeroDivisors_iff_ne_zero]

theorem target_quasicoherent : (genericImageTarget M).IsQuasicoherent := by
  have : QuasiCompact (fromSpecFunctionField X) :=
    ⟨fun _ _ _ ↦ Set.Finite.isCompact (Set.toFinite _)⟩
  have : QuasiSeparated (fromSpecFunctionField X) := by infer_instance
  exact isQuasicoherent_pushforward _ _

end Curves.TorsionFreeQuotient
