/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.GeometricLifts
public import Curves.GeometricDescent

/-! # Factoring an inseparable cover of full degree -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Cover

open Module ConstantExtension

section

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
  (f : X ⟶ Y) [IsDominant f] (g : Y ⟶ Z) [IsDominant g]

def fieldDegree : ℕ :=
  let _ := f.functionFieldMap.hom.toAlgebra
  finrank Y.functionField X.functionField

theorem fieldDegree_comp : fieldDegree (f ≫ g) = fieldDegree g * fieldDegree f := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := g.functionFieldMap.hom.toAlgebra
  let _ := (f ≫ g).functionFieldMap.hom.toAlgebra
  have : IsScalarTower Z.functionField Y.functionField X.functionField :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Scheme.Hom.functionFieldMap_comp f g))
  exact (finrank_mul_finrank Z.functionField Y.functionField X.functionField).symm

end

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
  (f : X ⟶ Y) [IsDominant f] [f.IsOver (Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  {p e : ℕ} [ExpChar k p]

theorem FieldPowers.degree_le (h : FieldPowers f (p ^ e)) : fieldDegree f ≤ p ^ e := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have := geometricallyReduced_functionField k X
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  let i := f.functionFieldAlgHom k
  let E := i.fieldRange
  have hi (a : Y.functionField) :
      algebraMap E X.functionField (i.equivFieldRange a) = f.functionFieldMap.hom a :=
    f.functionFieldAlgHom_apply k a
  have eq : fieldDegree f = finrank E X.functionField :=
    Algebra.finrank_eq_of_equiv_equiv i.equivFieldRange.toRingEquiv
      (RingEquiv.refl X.functionField) (RingHom.ext hi)
  rw [eq]
  apply (degree_le_of_powers k X.functionField Scheme.IsCurveOver.isFunctionField p e E _).2
  intro x
  obtain ⟨a, ha⟩ := h x
  exact ⟨a, (f.functionFieldAlgHom_apply k a).trans ha⟩

theorem FieldPowers.degree_le_prime (h : FieldPowers f p) : fieldDegree f ≤ p := by
  simpa using FieldPowers.degree_le k f (e := 1) (p := p) (by rwa [pow_one])

variable [IsRegular X] [IsRegular Y] [IsFinite f]

theorem FieldPowers.factor_degree (h : FieldPowers f (p ^ (e + 1)))
    (hd : fieldDegree f = p ^ (e + 1)) :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : Z.IsCurveOver k) (_ : IsRegular Z)
      (π : X ⟶ Z) (g : Z ⟶ Y) (_ : IsDominant π) (_ : IsFinite π) (_ : π.IsOver (Spec (.of k)))
      (_ : IsDominant g) (_ : IsFinite g) (_ : g.IsOver (Spec (.of k))),
      π ≫ g = f ∧ FieldPowers π (p ^ e) ∧ FieldPowers g p ∧
        fieldDegree π = p ^ e ∧ fieldDegree g = p := by
  obtain ⟨Z, hz, hc, hr, π, g, h₁, h₂, h₃, h₄, h₅, h₆, he, hπ, hg⟩ := h.factor k f
  have := geometric_cover π k
  have hu := hπ.degree_le k π
  have hl := hg.degree_le_prime k g
  subst f
  rw [fieldDegree_comp, pow_succ'] at hd
  refine ⟨Z, hz, hc, hr, π, g, h₁, h₂, h₃, h₄, h₅, h₆, rfl, hπ, hg, hu.antisymm ?_,
    hl.antisymm ?_⟩
  · exact Nat.le_of_mul_le_mul_left (hd.ge.trans (Nat.mul_le_mul_right _ hl)) (expChar_pos k p)
  · exact Nat.le_of_mul_le_mul_right (hd.ge.trans (Nat.mul_le_mul_left _ hu))
      (pow_pos (expChar_pos k p) e)

end Curves.Cover
