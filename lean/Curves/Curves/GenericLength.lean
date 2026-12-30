/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TwistLift
public import Curves.PowerFactor
public import TauCeti.RingTheory.Length

/-! # Generic length and the degree of a lift to a normalization -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.GenericLength

variable (L A D E F : Type*) [Field L] [CommRing A] [IsLocalRing A]
  [Field D] [Field E] [Field F] [Algebra L A] [Algebra A D] [Algebra D E]
  [Algebra A E] [IsScalarTower A D E] [Algebra L E] [IsScalarTower L A E]
  [Algebra E F] [Algebra L F] [IsScalarTower L E F]

omit [IsLocalRing A] in
theorem length_over_quotient [FiniteDimensional D E] (h : Function.Surjective (algebraMap A D)) :
    length A E = finrank D E := by
  rw [length_eq_of_surjective h, length_eq_finrank]

variable [FiniteDimensional L A]

theorem length_eq_of_rank (h : finrank L E = finrank L A) :
    (length A A).toNat = (length A E).toNat := by
  have hpos : 0 < finrank L A := finrank_pos
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField L A E,
    TauCeti.finrank_eq_length_mul_finrank_residueField L A A] at h
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField L A A] at hpos
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hpos) h.symm

theorem length_eq_degree [FiniteDimensional D E] (hs : Function.Surjective (algebraMap A D))
    (hne : 0 < finrank E F) (h : finrank L F = finrank L A * finrank E F) :
    (length A A).toNat = finrank D E := by
  have he : finrank L E = finrank L A :=
    Nat.eq_of_mul_eq_mul_right hne ((finrank_mul_finrank L E F).trans h)
  rw [length_eq_of_rank L A E he, length_over_quotient A D E hs, ENat.toNat_natCast]

end Curves.GenericLength

namespace Curves.Cover

variable {T W V : Scheme.{u}} [IrreducibleSpace T] [IsIntegral W] [IsIntegral V]
  (i : W ⟶ T) [IsClosedImmersion i] [IsDominant i]

theorem generic_surjective : Function.Surjective i.functionFieldMap.hom := by
  have h {x y : T} (he : x = y) :
      IsIso (T.presheaf.stalkSpecializes (specializes_of_eq he)) := by
    subst y
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    infer_instance
  let g := T.presheaf.stalkSpecializes (specializes_of_eq i.genericPoint_eq_of_isDominant)
  have := h i.genericPoint_eq_of_isDominant
  have he : g ≫ i.stalkMap (genericPoint W) = i.functionFieldMap := by
    rw [i.eq_functionFieldMap_iff, Spec.map_comp_assoc]
    unfold g
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [← he]
  exact (i.stalkMap_surjective (genericPoint W)).comp (ConcreteCategory.bijective_of_isIso g).2

theorem normalized_generic_surjective (ν : V ⟶ W) [IsModification ν] :
    Function.Surjective (ν ≫ i).functionFieldMap.hom := by
  have := Modification.field_iso ν
  rw [Scheme.Hom.functionFieldMap_comp]
  exact (ConcreteCategory.bijective_of_isIso ν.functionFieldMap).2.comp (generic_surjective i)

end Curves.Cover
