/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TwistLength

/-! # Relative Frobenius through the normalization of the reduced twist -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

open ConstantExtension
attribute [local instance] ConstantExtension.over

variable (k : Type u) [Field k] {X Z V : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Z.Over (Spec (.of k))] [Z.IsCurveOver k]
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [∀ v : V, IsRegularLocalRing (V.presheaf.stalk v)]
  (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π]
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)

omit [∀ v : V, IsRegularLocalRing (V.presheaf.stalk v)] [CharP k p]
  [π.IsOver (Spec (.of k))] in
theorem twist_lift_unique [Algebra k k] [IsIntegral (base k k X).nilradical.subscheme]
    (ν : V ⟶ (base k k X).nilradical.subscheme) [IsModification ν] [ν.IsOver (Spec (.of k))]
    (ρ σ : Z ⟶ V) [IsDominant ρ] [IsDominant σ] [ρ.IsOver (Spec (.of k))]
    [σ.IsOver (Spec (.of k))]
    (h : π ≫ ρ ≫ ν ≫ (base k k X).nilradical.subschemeι ≫ projection k k X =
         π ≫ σ ≫ ν ≫ (base k k X).nilradical.subschemeι ≫ projection k k X) : ρ = σ := by
  let i := (base k k X).nilradical.subschemeι
  refine lift_modification_unique (σ ≫ ν) ν ρ σ ?_ rfl
  rw [← cancel_mono i, Category.assoc, Category.assoc]
  exact twist_map_unique k π _ _ (by simp only [Category.assoc]; exact h)

/-- Lemma 6.2, valid for any finite regular modification of the reduced twist. -/
theorem twist_factorization [IsNormalScheme Z] [IsFinite π] :
    let _ := π.functionFieldMap.hom.toAlgebra
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let T := base k k X
    let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
    let _ : IrreducibleSpace T := irreducible k k X
      (show HasPowers (p ^ e) (algebraMap k k) from fun c ↦ ⟨c, rfl⟩)
    IsPurelyInseparable Z.functionField X.functionField →
    fieldDegree π = p ^ e →
    ∀ (ν : V ⟶ T.nilradical.subscheme) [IsFinite ν] [IsModification ν]
      [ν.IsOver (Spec (.of k))],
      ∃ (ρ : Z ⟶ V) (_ : IsDominant ρ), IsFinite ρ ∧ ρ.IsOver (Spec (.of k)) ∧
        π ≫ ρ ≫ ν ≫ T.nilradical.subschemeι ≫ projection k k X = X.iterateFrobenius p hx e ∧
        fieldDegree ρ = (Module.length T.functionField T.functionField).toNat ∧
        ∀ (σ : Z ⟶ V) [IsDominant σ] [σ.IsOver (Spec (.of k))],
          π ≫ σ ≫ ν ≫ T.nilradical.subschemeι ≫ projection k k X = X.iterateFrobenius p hx e →
            σ = ρ := by
  intro _ _ T hx _ hp hd ν _ _ _
  have hK : HasPowers (p ^ e) (algebraMap k k) := fun c ↦ ⟨c, rfl⟩
  have := reduction_curve k k X hK
  have := reduction_surjective T
  obtain ⟨ρ, hρ, hf, ho, fac⟩ := exists_twist_lift k π p e hp hd ν
  refine ⟨ρ, hρ, hf, ho, fac, ?_, ?_⟩
  · exact (twist_length k π p e hK (ν ≫ T.nilradical.subschemeι) ρ
      (normalized_generic_surjective _ ν) hd hx (by rw [Category.assoc ν]; exact fac)).symm
  · intro σ _ _ hσ
    exact twist_lift_unique k π ν σ ρ (hσ.trans fac.symm)

end Curves.Cover
