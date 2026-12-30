/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ReductionLift
public import Curves.ReverseFrobenius

/-! # The unique factorization through the normalized reduction of a twist -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

open ConstantExtension
attribute [local instance] ConstantExtension.over

variable {T Z V : Scheme.{u}} [IsNormalScheme Z] [IsIntegral V]
  [IsIntegral T.nilradical.subscheme]
  (k : Type u) [Field k] [Z.Over (Spec (.of k))] [T.Over (Spec (.of k))]
  [V.Over (Spec (.of k))]
  (f : Z ⟶ T) [f.IsOver (Spec (.of k))] [Surjective f] [IsFinite f]
  (ν : V ⟶ T.nilradical.subscheme) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]

omit [Surjective f] [IsFinite f] [IsIntegral T.nilradical.subscheme] in
theorem reductionLift_over : (reductionLift f).IsOver (Spec (.of k)) := by
  constructor
  rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc, reductionLift_comp,
    comp_over]

theorem normalized_lift [IsIntegral Z] :
    ∃ (ρ : Z ⟶ V) (_ : IsDominant ρ), IsFinite ρ ∧ ρ.IsOver (Spec (.of k)) ∧
      ρ ≫ ν ≫ T.nilradical.subschemeι = f := by
  have := reductionLift_finite f
  have := reductionLift_surjective f
  have := reductionLift_over k f
  obtain ⟨ρ, hρ, hf, he⟩ := lift_modification (reductionLift f) ν
  refine ⟨ρ, hρ, hf, ⟨?_⟩, by rw [← Category.assoc, he, reductionLift_comp]⟩
  rw [← comp_over ν (Spec (.of k)), ← Category.assoc, he, comp_over]

section Twist

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k] [Z.IsCurveOver k]
  (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π] [IsFinite π]
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)

omit [IsNormalScheme Z] [π.IsOver (Spec (.of k))] [IsDominant π] [IsFinite π]
  [Z.IsCurveOver k] [X.IsCurveOver k] [CharP k p] [Z.Over (Spec (.of k))] in
theorem twist_surjective [Algebra k k] (hK : HasPowers (p ^ e) (algebraMap k k))
    [ExpChar k p] (g : Z ⟶ base k k X) (hx : (p : Γ(X, ⊤)) = 0)
    (fac : π ≫ g ≫ projection k k X = X.iterateFrobenius p hx e) : Surjective g := by
  have ho := HasPowers.baseChange_homeomorph _ (square k k X) hK
  constructor
  intro y
  refine ⟨π (projection k k X y), ho.injective ?_⟩
  change (π ≫ g ≫ projection k k X) (projection k k X y) = _
  rw [fac, Scheme.iterateFrobenius_apply]

omit [IsNormalScheme Z] [π.IsOver (Spec (.of k))] [IsFinite π] in
theorem twist_map_unique [Algebra k k] (g h : Z ⟶ base k k X)
    [g.IsOver (Spec (.of k))] [h.IsOver (Spec (.of k))]
    (he : π ≫ g ≫ projection k k X = π ≫ h ≫ projection k k X) : g = h := by
  have := Curves.ConstantExtension.proper k k X
  refine ext_of_isDominant_of_isSeparated (base k k X ↘ Spec (.of k))
    ((comp_over g _).trans (comp_over h _).symm) π ?_
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _).symm)
  · rw [Category.assoc, Category.assoc]
    exact congrArg (π ≫ ·) ((comp_over g _).trans (comp_over h _).symm)

theorem exists_twist_lift :
    let _ := π.functionFieldMap.hom.toAlgebra
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let T := base k k X
    let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
    IsPurelyInseparable Z.functionField X.functionField →
    Module.finrank Z.functionField X.functionField = p ^ e →
    ∀ (n : V ⟶ T.nilradical.subscheme) [IsFinite n] [IsModification n]
      [n.IsOver (Spec (.of k))],
      ∃ (ρ : Z ⟶ V) (_ : IsDominant ρ), IsFinite ρ ∧ ρ.IsOver (Spec (.of k)) ∧
        π ≫ ρ ≫ n ≫ T.nilradical.subschemeι ≫ projection k k X = X.iterateFrobenius p hx e := by
  intro _ _ S hx hp hd n _ _ _
  obtain ⟨g, hg, hf, fac⟩ := exists_twist_map k π p e hp hd
  have hK : HasPowers (p ^ e) (algebraMap k k) := fun a ↦ ⟨a, rfl⟩
  have := reduction_curve k k X hK
  have := twist_surjective k π p e hK g hx fac
  obtain ⟨ρ, hρ, hF, ho, he⟩ := normalized_lift k g n
  refine ⟨ρ, hρ, hF, ho, ?_⟩
  rw [← fac, ← he, Category.assoc, Category.assoc]

end Twist

end Curves.Cover
