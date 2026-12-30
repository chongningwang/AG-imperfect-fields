/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.Smooth
public import Curves.SmoothDelta
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-! # Smooth points with separable residue fields -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

def fieldStalk (s : Spec (.of k)) :
    CommRingCat.of k ⟶ (Spec (.of k)).presheaf.stalk s :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ s trivial

instance fieldStalk_isIso (s : Spec (.of k)) : IsIso (fieldStalk k s) := by
  have h : s = IsLocalRing.closedPoint (CommRingCat.of k) := Subsingleton.elim _ _
  subst s
  unfold fieldStalk
  erw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]
  infer_instance

theorem fieldStalk_comp (x : X) :
    ((X ↘ Spec (.of k)).stalkMap x).hom.comp (fieldStalk k ((X ↘ Spec (.of k)) x)).hom =
      algebraMap k (X.presheaf.stalk x) := by
  ext c
  change (X ↘ Spec (.of k)).stalkMap x
    ((Spec (.of k)).presheaf.germ ⊤ _ trivial ((Scheme.ΓSpecIso (.of k)).inv c)) = _
  erw [Scheme.Hom.germ_stalkMap_apply, Scheme.algebraMap_stalk_eq_baseRingToStalk,
    Scheme.baseRingToStalk_apply, baseRingToGlobalSections_apply]
  rfl

variable [LocallyOfFinitePresentation (X ↘ Spec (.of k))]

theorem essFiniteType_stalk (x : X) : Algebra.EssFiniteType k (X.presheaf.stalk x) := by
  rw [← RingHom.essFiniteType_algebraMap, ← fieldStalk_comp,
    RingHom.EssFiniteType.respectsIso.cancel_left_isIso]
  exact (X ↘ Spec (.of k)).essFiniteType_stalkMap_toAlgebra x

theorem smoothAt_iff (x : X) :
    x ∈ (X ↘ Spec (.of k)).smoothLocus ↔ Algebra.FormallySmooth k (X.presheaf.stalk x) := by
  rw [Scheme.Hom.mem_smoothLocus, ← RingHom.formallySmooth_algebraMap, ← fieldStalk_comp,
    RingHom.FormallySmooth.respectsIso.cancel_left_isIso]

theorem smoothAt_of_separable (x : X) [IsRegularLocalRing (X.presheaf.stalk x)]
    (hs : Algebra.IsSeparable k (X.residueField x)) : x ∈ (X ↘ Spec (.of k)).smoothLocus := by
  have := essFiniteType_stalk k X x
  have : Algebra.IsSeparable k (IsLocalRing.ResidueField (X.presheaf.stalk x)) := hs
  have := Algebra.FormallyEtale.of_isSeparable k (IsLocalRing.ResidueField (X.presheaf.stalk x))
  exact (smoothAt_iff k X x).mpr TauCeti.formallySmooth_of_isRegularLocalRing

end Curves
