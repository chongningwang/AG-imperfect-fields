/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.NormalizationComparison
public import Curves.ReducedExtension

/-! # Finite maps through the reduction and its normalization -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

variable {Z T : Scheme.{u}} [IsReduced Z] (f : Z ⟶ T)

def reductionLift : Z ⟶ T.nilradical.subscheme :=
  IsClosedImmersion.lift T.nilradical.subschemeι f
    (by rw [Scheme.IdealSheafData.ker_subschemeι]; exact f.nilradical_le_ker)

theorem reductionLift_comp : reductionLift f ≫ T.nilradical.subschemeι = f :=
  IsClosedImmersion.lift_fac _ _ _

theorem reductionLift_finite [IsFinite f] : IsFinite (reductionLift f) := by
  have : IsFinite (reductionLift f ≫ T.nilradical.subschemeι) := by
    rw [reductionLift_comp]; infer_instance
  exact IsFinite.of_comp _ T.nilradical.subschemeι

theorem reductionLift_surjective [Surjective f] : Surjective (reductionLift f) := by
  constructor
  intro y
  obtain ⟨z, hz⟩ := f.surjective (T.nilradical.subschemeι y)
  refine ⟨z, T.nilradical.subschemeι.injective ?_⟩
  change (reductionLift f ≫ T.nilradical.subschemeι) z = _
  rwa [reductionLift_comp]

section Normal

variable {X V W : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [IsIntegral W] [IsIntegral V]
  (g : X ⟶ W) [IsDominant g] [IsFinite g]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν]

theorem lift_modification :
    ∃ (ρ : X ⟶ V) (_ : IsDominant ρ), IsFinite ρ ∧ ρ ≫ ν = g := by
  have := Modification.field_iso ν
  obtain ⟨ρ, hρ, hf, hc, _⟩ := lift_field g ν
    (inv ν.functionFieldMap ≫ g.functionFieldMap) (by simp)
  exact ⟨ρ, hρ, hf, hc⟩

omit [IsNormalScheme X] [IsDominant g] [IsFinite g] [IsFinite ν] in
theorem lift_modification_unique (ρ σ : X ⟶ V) [IsDominant ρ] [IsDominant σ]
    (hρ : ρ ≫ ν = g) (hσ : σ ≫ ν = g) : ρ = σ := by
  have := Modification.field_iso ν
  have he : ρ.functionFieldMap = σ.functionFieldMap := by
    rw [← cancel_epi ν.functionFieldMap, ← Scheme.Hom.functionFieldMap_comp,
      ← Scheme.Hom.functionFieldMap_comp]
    congr 1
    exact hρ.trans hσ.symm
  apply ext_of_isDominant_of_isSeparated ν (hρ.trans hσ.symm) (X.fromSpecStalk (genericPoint X))
  rw [← ρ.SpecMap_functionFieldMap_fromSpecStalk, ← σ.SpecMap_functionFieldMap_fromSpecStalk, he]

end Normal

end Curves.Cover
