/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.PointPlace
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-! # A rational parameter has a single simple rational zero -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module
open IsDiscreteValuationRing

universe u

namespace Curves

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k] [IsRegular X] (w : closedPoints X)

theorem pointPlace_positive
    {t : X.presheaf.stalk w.val} (ht : t ≠ 0) (hn : ¬ IsUnit t) :
    0 < (pointPlace k w).ord (algebraMap _ X.functionField t) := by
  have := closedPoint_dvr k w
  rw [pointPlace_order k w t]
  exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ (ENat.toNat_eq_zero.mp h).elim
    (fun he ↦ hn (addVal_eq_zero_iff.mp he)) (fun he ↦ ht (addVal_eq_top_iff.mp he)))

theorem pointPlace_uniformizer {t : X.presheaf.stalk w.val}
    (ht : (pointPlace k w).ord (algebraMap _ X.functionField t) = 1) : Irreducible t := by
  have := closedPoint_dvr k w
  rw [pointPlace_order k w t] at ht
  have h : (addVal _ t).toNat = 1 := by exact_mod_cast ht
  apply TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mp
  rw [← ENat.natCast_toNat (show addVal _ t ≠ ⊤ by
    intro he; rw [he, ENat.toNat_top] at h; contradiction), h, Nat.cast_one]

variable (i : RatFunc k ≃ₐ[k] X.functionField)

def rationalZero : closedPoints X :=
  modelPoint i.symm (Place.adicOfIrreducible Polynomial.irreducible_X)

theorem rationalZero_degree : finrank k (X.residueField (rationalZero i).val) = 1 := by
  rw [← pointPlace_degree k]
  unfold rationalZero modelPoint pointPlace
  rw [placePoint_place]
  refine (Place.degree_equivOfRingEquiv (RingEquiv.refl k) i.toRingEquiv i.commutes
    (Place.adicOfIrreducible Polynomial.irreducible_X)).trans ?_
  rw [Place.degree_adicOfIrreducible,
    Polynomial.natDegree_X]

theorem rationalZero_order :
    (pointPlace k (rationalZero i)).ord (i RatFunc.X) = 1 := by
  unfold rationalZero modelPoint pointPlace
  rw [placePoint_place]
  refine (Place.ord_equivOfRingEquiv (RingEquiv.refl k) i.toRingEquiv i.commutes
    (Place.adicOfIrreducible Polynomial.irreducible_X) (i RatFunc.X)).trans ?_
  change (Place.adicOfIrreducible (Polynomial.irreducible_X (R := k))).ord
    (i.symm (i RatFunc.X)) = _
  rw [i.symm_apply_apply, Place.ord_adicOfIrreducible_X_self]

theorem rationalZero_unique {t : X.presheaf.stalk w.val}
    (ht : algebraMap _ X.functionField t = i RatFunc.X) (hn : ¬ IsUnit t) :
    w = rationalZero i ∧ Irreducible t := by
  have hz : t ≠ 0 := fun h ↦ RatFunc.X_ne_zero (K := k) (i.injective
    (ht.symm.trans (by rw [h, map_zero, map_zero])))
  have hp := pointPlace_positive (k := k) w hz hn
  rw [ht] at hp
  let f := Place.equivOfRingEquiv (RingEquiv.refl k) i.toRingEquiv i.commutes
  obtain ⟨P, hP⟩ := f.surjective (pointPlace k w)
  have ho : P.ord RatFunc.X = (pointPlace k w).ord (i RatFunc.X) := by
    rw [← hP]
    symm
    refine (Place.ord_equivOfRingEquiv (RingEquiv.refl k) i.toRingEquiv i.commutes P
      (i RatFunc.X)).trans ?_
    change P.ord (i.symm (i RatFunc.X)) = _
    rw [i.symm_apply_apply]
  have he := Place.ord_X_pos_iff.mp (ho.symm ▸ hp)
  subst P
  refine ⟨?_, pointPlace_uniformizer (k := k) w ?_⟩
  · exact (placePoint_pointPlace k w).symm.trans (congrArg placePoint hP.symm)
  · rw [ht, ← ho, Place.ord_adicOfIrreducible_X_self]

end Curves
