/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ClosedPoints
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.FieldTheory.FunctionField.Place.Equiv

/-! # Stalk orders at the closed point of a place -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsRegular X]

def curvePlaces (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [X.IsCurveOver k] [IsRegular X] : CodimensionOnePoint X ≃ Place k X.functionField := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  exact CodimensionOnePoint.equivPlace (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k))

def placePoint (P : Place k X.functionField) : closedPoints X :=
  ⟨((curvePlaces k X).symm P).val, mem_closedPoints_iff.mpr
    (isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
      (Scheme.IsCurveOver.coheight_le_one (k := k)) ((curvePlaces k X).symm P).property)⟩

theorem placePoint_injective :
    Function.Injective (placePoint (k := k) (X := X)) := by
  intro P Q h
  apply (curvePlaces k X).symm.injective
  apply Subtype.ext
  exact congrArg (fun a : closedPoints X ↦ a.val) h

theorem placePoint_place (P : Place k X.functionField) :
    let _ := closedPoint_dvr k (placePoint P)
    X.toPlace (k := k) (placePoint P).val = P := by
  intro _
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  exact (CodimensionOnePoint.equivPlace_apply
    (Scheme.IsCurveOver.valuativeCriterion_existence k X)
    (Scheme.IsCurveOver.coheight_le_one (k := k)) ((curvePlaces k X).symm P)).symm.trans
    ((curvePlaces k X).apply_symm_apply P)

theorem placePoint_inverse (P : Place k X.functionField) {r : X.functionField}
    {n : ℕ} (hn : 0 < n) (hr : P.ord r = -(n : ℤ)) :
    let _ := closedPoint_dvr k (placePoint P)
    ∃ a : X.presheaf.stalk (placePoint P).val, IsDiscreteValuationRing.addVal _ a = n ∧
      r = (algebraMap _ X.functionField a)⁻¹ := by
  intro _
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  let x := (curvePlaces k X).symm P
  have hx : X.toPlace (k := k) (x : X) = P := placePoint_place P
  have hi : (X.toPlace (k := k) (x : X)).ord r⁻¹ = n := by
    rw [hx, Place.ord_inv, hr, neg_neg]
  obtain ⟨a, ha⟩ := (X.mem_toPlace_integers_iff_exists_stalk (k := k) (x : X) r⁻¹).mp
    ((X.toPlace (k := k) (x : X)).mem_integers_iff_ord_nonneg.mpr (by rw [hi]; positivity))
  rw [← ha, CodimensionOnePoint.toPlace_ord, TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk
    x.property, Ring.ord_eq_addVal] at hi
  change ∃ b : X.presheaf.stalk (x : X), IsDiscreteValuationRing.addVal _ b = n ∧
    r = (algebraMap _ X.functionField b)⁻¹
  refine ⟨a, ?_, by rw [ha, inv_inv]⟩
  have ho : (IsDiscreteValuationRing.addVal _ a).toNat = n := by exact_mod_cast hi
  exact (ENat.natCast_toNat (fun h ↦ by rw [h, ENat.toNat_top] at ho; omega)).symm.trans
    (congrArg Nat.cast ho)

variable {F : Type u} [Field F] [Algebra k F] (i : X.functionField ≃ₐ[k] F)

def modelPoint (P : Place k F) : closedPoints X :=
  placePoint (Place.equivOfRingEquiv (RingEquiv.refl k) i.symm.toRingEquiv i.symm.commutes P)

theorem modelPoint_injective : Function.Injective (modelPoint i) :=
  placePoint_injective.comp (Place.equivOfRingEquiv (RingEquiv.refl k)
    i.symm.toRingEquiv i.symm.commutes).injective

theorem modelPoint_inverse (P : Place k F) {r : F} {n : ℕ} (hn : 0 < n)
    (hr : P.ord r = -(n : ℤ)) :
    let _ := closedPoint_dvr k (modelPoint i P)
    ∃ a : X.presheaf.stalk (modelPoint i P).val, IsDiscreteValuationRing.addVal _ a = n ∧
      i.symm r = (algebraMap _ X.functionField a)⁻¹ := by
  unfold modelPoint
  apply placePoint_inverse _ hn
  refine (Place.ord_equivOfRingEquiv (RingEquiv.refl k) i.symm.toRingEquiv
    i.symm.commutes P (i.symm r)).trans ?_
  change P.ord (i (i.symm r)) = _
  rw [i.apply_symm_apply, hr]

end Curves
