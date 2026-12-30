/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.CoverBranches
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Residue-degree weighted sums under isomorphisms -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

variable {Z Z' : Scheme.{u}} (a : Z ≅ Z')

/-- A scheme isomorphism identifies the closed points in both directions. -/
def closedEquiv : closedPoints Z ≃ closedPoints Z' where
  toFun := onClosed a.hom
  invFun := onClosed a.inv
  left_inv x := Subtype.ext (by change (a.hom ≫ a.inv) x.val = x.val; rw [a.hom_inv_id]; rfl)
  right_inv x := Subtype.ext (by change (a.inv ≫ a.hom) x.val = x.val; rw [a.inv_hom_id]; rfl)

variable (k : Type u) [Field k] [Z.Over (Spec (.of k))] [Z'.Over (Spec (.of k))]
  [a.hom.IsOver (Spec (.of k))]

theorem residue_degree_iso (x : closedPoints Z) :
    finrank k (Z'.residueField (closedEquiv a x).val) = finrank k (Z.residueField x.val) := by
  let e := (asIso (a.hom.residueFieldMap x.val)).commRingCatIsoToRingEquiv
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl k) e
    (RingHom.ext fun c ↦ (a.hom.residueFieldMap_algebraMap k x.val c).symm)

/-- Transport a sum with absolute residue degrees along a curve isomorphism. -/
theorem weighted_finsum_iso {M : Type*} [AddCommMonoid M] (F : closedPoints Z → M)
    (G : closedPoints Z' → M) (h : ∀ x, F x = G (closedEquiv a x)) :
    ∑ᶠ x, finrank k (Z.residueField x.val) • F x =
      ∑ᶠ y, finrank k (Z'.residueField y.val) • G y := by
  refine finsum_eq_of_bijective (closedEquiv a) (closedEquiv a).bijective fun x ↦ ?_
  rw [residue_degree_iso a k x, h x]

end Curves.Cover
