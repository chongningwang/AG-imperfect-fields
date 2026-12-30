/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TwistFactorization
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-! # Normalization when the individual Frobenius twist is reduced -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

open ConstantExtension
attribute [local instance] ConstantExtension.over

section

variable {Z V : Scheme.{u}} [IsIntegral Z] [IsIntegral V] (ρ : Z ⟶ V) [IsDominant ρ]

theorem field_iso_of_degree_one (h : fieldDegree ρ = 1) : IsIso ρ.functionFieldMap := by
  let _ := ρ.functionFieldMap.hom.toAlgebra
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (show Module.finrank V.functionField Z.functionField = 1 from h))

end

theorem modification_of_degree_one {Z V : Scheme.{u}} [IsIntegral Z] (ρ : Z ⟶ V)
    [IsDominant ρ] (k : Type u) [Field k] [V.Over (Spec (.of k))]
    [V.IsCurveOver k] [IsNormalScheme Z] [IsFinite ρ] (h : fieldDegree ρ = 1) :
    IsModification ρ := by
  have := field_iso_of_degree_one ρ h
  exact modification_of_field_iso k ρ

theorem generic_length_one (T : Scheme.{u}) [IsIntegral T] :
    (Module.length T.functionField T.functionField).toNat = 1 := by
  rw [Module.length_eq_one]
  rfl

variable (k : Type u) [Field k] {X Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Z.Over (Spec (.of k))] [Z.IsCurveOver k]
  [IsNormalScheme Z] (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsFinite π] [IsDominant π]
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)

theorem reduced_twist_modification :
    let _ := π.functionFieldMap.hom.toAlgebra
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let T := base k k X
    let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
    IsPurelyInseparable Z.functionField X.functionField → fieldDegree π = p ^ e →
    IsReduced T →
    ∃ μ : Z ⟶ T, μ.IsOver (Spec (.of k)) ∧ IsFinite μ ∧ IsModification μ ∧
      π ≫ μ ≫ projection k k X = X.iterateFrobenius p hx e := by
  intro _ _ T hx hp hd ht
  have hK : HasPowers (p ^ e) (algebraMap k k) := fun c ↦ ⟨c, rfl⟩
  have := curve_of_reduced k k X hK
  let W := T.nilradical.subscheme
  let i := T.nilradical.subschemeι
  have := reduction_curve k k X hK
  have := reduction_surjective T
  have : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  let V := (W.fromSpecStalk (genericPoint W)).normalization
  let ν := (W.fromSpecStalk (genericPoint W)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of k))
  let _ : V.Over (Spec (.of k)) := ⟨ν ≫ W ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Scheme.IsCurveOver.isRegular_normalization (X := W) k
  obtain ⟨ρ, hρ, hf, ho, fac, hr, -⟩ := twist_factorization k π p e hp hd ν
  have := modification_of_degree_one ρ k (hr.trans (generic_length_one T))
  exact ⟨ρ ≫ ν ≫ i, inferInstance, inferInstance, inferInstance, by
    simp only [Category.assoc]; exact fac⟩

theorem reduced_twist_spec [IsNormalScheme X] :
    let _ := π.functionFieldMap.hom.toAlgebra
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let T := base k k X
    let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
    IsPurelyInseparable Z.functionField X.functionField → fieldDegree π = p ^ e →
    IsReduced T →
    ∃ μ : Z ⟶ T, μ.IsOver (Spec (.of k)) ∧ IsFinite μ ∧ IsModification μ ∧
      π ≫ μ ≫ projection k k X = X.iterateFrobenius p hx e ∧
      Function.Injective μ ∧ ∀ z, HasPowers (p ^ e) (μ.stalkMap z).hom := by
  intro _ _ T hx hp hd ht
  have hK : HasPowers (p ^ e) (algebraMap k k) := fun c ↦ ⟨c, rfl⟩
  have := curve_of_reduced k k X hK
  obtain ⟨μ, ho, hf, hm, fac⟩ := reduced_twist_modification k π p e hp hd ht
  exact ⟨μ, ho, hf, hm, fac, HasPowers.of_baseChange _ μ (square k k X) hK⟩

end Curves.Cover
