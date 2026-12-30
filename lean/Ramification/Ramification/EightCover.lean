/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EightTwist
public import Curves.CoordinateMap

/-! # The degree-eight coordinate on the source -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module IsLocalRing
open Curves Curves.Cover Curves.Modification Ramification.Curve

universe u

namespace Ramification.Five

variable {k : Type u} [Field k]

attribute [local instance] line_regular lineModel_regular Curves.ConstantExtension.over
open Curves.ConstantExtension IntermediateField

def pureDegree {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (f : V ⟶ W) [IsDominant f] (q : ℕ) : Prop :=
  let _ := f.functionFieldMap.hom.toAlgebra
  Field.finSepDegree W.functionField V.functionField = 1 ∧
    Field.finInsepDegree W.functionField V.functionField = q

theorem compose {U V W : Scheme.{u}} [IsIntegral U] [IsIntegral V] [IsIntegral W]
    (f : U ⟶ V) [IsDominant f] (g : V ⟶ W) [IsDominant g]
    (hf : pureDegree f 2) (hg : pureDegree g 4) : pureDegree (f ≫ g) 8 := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := g.functionFieldMap.hom.toAlgebra
  let _ := (f ≫ g).functionFieldMap.hom.toAlgebra
  have : IsScalarTower W.functionField V.functionField U.functionField :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Scheme.Hom.functionFieldMap_comp f g))
  have hd : finrank V.functionField U.functionField = 2 := by
    rw [← Field.finSepDegree_mul_finInsepDegree, hf.1, hf.2, one_mul]
  have he : finrank W.functionField V.functionField = 4 := by
    rw [← Field.finSepDegree_mul_finInsepDegree, hg.1, hg.2, one_mul]
  have := Module.finite_of_finrank_pos (hd.symm ▸ (by decide : 0 < 2) :
    0 < finrank V.functionField U.functionField)
  have := Module.finite_of_finrank_pos (he.symm ▸ (by decide : 0 < 4) :
    0 < finrank W.functionField V.functionField)
  have hs : Field.finSepDegree W.functionField U.functionField = 1 := by
    rw [← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic _ V.functionField, hg.1, hf.1]
  refine ⟨hs, ?_⟩
  rw [← one_mul (Field.finInsepDegree _ _), ← hs, Field.finSepDegree_mul_finInsepDegree,
    ← finrank_mul_finrank _ V.functionField, hd, he]

variable [CharP k 2] {a b : k} {E : Type u} [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
  {y : E} (hy : y ^ 2 = algebraMap (RatFunc k) E (rad a b))
  (hg : IntermediateField.adjoin (RatFunc k) {y} = ⊤)

include hy hg in
theorem cover :
    ∃ (f : lineModel k E ⟶ projectiveLine k) (_ : IsDominant f) (_ : IsFinite f)
      (_ : f.IsOver (Spec (.of k))), pureDegree f 8 ∧
      lineEquiv k E (f.functionFieldMap.hom ((projectiveLine.functionFieldEquiv k).symm
        RatFunc.X)) = algebraMap (RatFunc k) E (RatFunc.X ^ 4) := by
  obtain ⟨g, _, _, _, hx, hs, hi⟩ := power_coordinate k (projectiveLine k) k
    (projectiveLine.functionFieldEquiv k) 2 2 (by rw [finrank_self]; decide)
  refine ⟨lineCover k E ≫ g, inferInstance, inferInstance, inferInstance,
    compose _ _ ?_ ⟨hs, hi.trans (by rw [finrank_self]; decide)⟩, ?_⟩
  · let _ := (lineCover k E).functionFieldMap.hom.toAlgebra
    obtain ⟨hd, hp⟩ := quadratic hy hg
    rw [← Field.finSepDegree_mul_finInsepDegree, hp, one_mul] at hd
    exact ⟨hp, hd⟩
  · rw [Scheme.Hom.functionFieldMap_comp]
    exact (line_pullback k E _).trans (congrArg (algebraMap (RatFunc k) E) hx)


end Ramification.Five
