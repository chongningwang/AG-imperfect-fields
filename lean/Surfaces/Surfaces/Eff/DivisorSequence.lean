/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.IdealRestriction
public import Surfaces.Eff.CurveProjection

/-! # Cartier restriction for a surface dualizing sheaf -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory Surfaces.Red

namespace Surfaces.Eff

universe u

namespace CartierResidue

variable {X Z : Scheme.{u}} {k K : Type u} [Field k] [Field K]

theorem curve_two [Z.Over (Spec (.of K))] [IsProper (Z ↘ Spec (.of K))]
    (amp : HasAmpleLine Z) (dim : topologicalKrullDim Z = 1)
    (A : Z.Modules) [A.IsQuasicoherent] : Subsingleton (Cohomology A 2) := by
  have := Scheme.IsSeparated.of_isSeparated (Z ↘ Spec (.of K))
  obtain ⟨J, fin, g, _, hg⟩ := amp.finite_map (k := K)
  obtain ⟨P, s, cov, aff⟩ := CanonicalExistence.two_sections_of_dim g dim
  refine subsingleton_cohomology_of_two_le_of_isAffineOpen A (aff 0) (aff 1)
    ((aff 0).inf (aff 1)) (top_unique ?_) 2 le_rfl
  refine cov.ge.trans ?_
  apply iSup_le
  intro i
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

variable (I : X.IdealSheafData)

theorem tensor_equivalence (cart : I.IsEffectiveCartier) :
    (tensorLeft I.sheaf).IsEquivalence := by
  have : (tensorRight I.sheaf).IsEquivalence := by
    rw [← cart.toInvertibleSheaf_obj, ← cart.toInvertibleSheaf.tensorRightDualEquivalence_inverse]
    infer_instance
  exact Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight I.sheaf).symm

variable {G : X.Modules ⥤ X.Modules} (adj : tensorLeft I.sheaf ⊣ G)
  [X.Over (Spec (.of k))] [IsNoetherian X]
  {N : X.Modules} [N.IsFinitePresentation] [(G.obj N).IsFinitePresentation]

theorem inclusion_mono (can : DualizingAt k X 2 N)
    (two : ∀ A : I.subscheme.Modules, A.IsQuasicoherent → Subsingleton (Cohomology A 2)) :
    Mono (inclusion I adj N) := by
  let f := inclusion I adj N
  let B := kernel f
  let a := kernel.ι f
  have fp : B.IsFinitePresentation := isFinitePresentation_kernel f
  have h : a ≫ f = 0 := kernel.condition f
  have z : (action I).app B = 0 := by
    have : Mono a := inferInstanceAs (Mono (kernel.ι f))
    rw [← cancel_mono a, zero_comp]
    have e := congrArg (adj.homEquiv B N).symm h
    unfold f inclusion at e
    erw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
      Adjunction.homEquiv_counit, Functor.map_zero, zero_comp, (action I).naturality,
      Functor.id_map] at e
    exact e
  have := supported I B z
  let i := I.subschemeι
  let A := (Scheme.Modules.pullback i).obj B
  let e := (cohomologyFunctor X 2).mapIso
    (asIso ((pullbackPushforwardAdjunction I.subschemeι).unit.app B)) ≪≫
      i.cohomologyPushforwardIsoOfIsAffineHom A 2
  have van : Subsingleton (Cohomology B 2) :=
    @Equiv.subsingleton _ _ e.addCommGroupIsoToAddEquiv.toEquiv (two A inferInstance)
  exact Abelian.mono_of_kernel_ι_eq_zero f ((can.no_maps van).elim a 0)

theorem divisor_sequence (cart : I.IsEffectiveCartier) (can : DualizingAt k X 2 N)
    (two : ∀ A : I.subscheme.Modules, A.IsQuasicoherent → Subsingleton (Cohomology A 2)) :
    ∃ z : inclusion I adj N ≫
        (pullbackPushforwardAdjunction I.subschemeι).unit.app (G.obj N) = 0,
      (ShortComplex.mk _ _ z).ShortExact := by
  have := tensor_equivalence I cart
  obtain ⟨z, ex⟩ := inclusion_exact I N adj
  exact ⟨z, .mk' ex (inclusion_mono I adj can two) (closed_restriction_epi _ _)⟩

/-- Twist by the inverse of the ideal line. -/
noncomputable def twistAdj (cart : I.IsEffectiveCartier) :
    tensorLeft I.sheaf ⊣ tensorRight cart.toInvertibleSheaf.dual.obj := by
  let L := cart.toInvertibleSheaf
  have a := L.tensorRightDualEquivalence.symm.toAdjunction
  change L.tensorRightDualEquivalence.inverse ⊣ L.tensorRightDualEquivalence.functor at a
  rw [L.tensorRightDualEquivalence_inverse, L.tensorRightDualEquivalence_functor] at a
  exact a.ofNatIsoLeft ((BraidedCategory.tensorLeftIsoTensorRight L.obj).symm ≪≫
    eqToIso (congrArg tensorLeft cart.toInvertibleSheaf_obj))

theorem adjunction_of_presentations (cart : I.IsEffectiveCartier) (can : DualizingAt k X 2 N)
    [I.subscheme.Over (Spec (.of k))] [I.subschemeι.IsOver (Spec (.of k))]
    (two : ∀ A : I.subscheme.Modules, A.IsQuasicoherent → Subsingleton (Cohomology A 2))
    (present : ∀ M : I.subscheme.Modules, M.IsFinitePresentation →
      ∃ (A : X.Modules) (_ : A.IsFinitePresentation) (p : A ⟶ (pushforward I.subschemeι).obj M),
        Epi p ∧ ∀ x, cohomologyMap p 1 x = 0) :
    DualizingAt k I.subscheme 1
      ((Scheme.Modules.pullback I.subschemeι).obj (N ⊗ cart.toInvertibleSheaf.dual.obj)) := by
  let L := cart.toInvertibleSheaf.dual
  have : ((tensorRight L.obj).obj N).IsFinitePresentation :=
    @TauCeti.SheafOfModules.isFinitePresentation_tensorObj _ _ _ _ X.sheaf _ _
      ‹N.IsFinitePresentation› (InvertibleSheaf.isFinitePresentation_obj L)
  obtain ⟨z, ex⟩ := divisor_sequence I (twistAdj I cart) cart can two
  have : (N ⊗ cart.toInvertibleSheaf.dual.obj).IsFinitePresentation :=
    ‹((tensorRight L.obj).obj N).IsFinitePresentation›
  exact adjunction I (twistAdj I cart) can _ z ex present

end CartierResidue

end Surfaces.Eff
