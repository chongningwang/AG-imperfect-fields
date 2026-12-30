/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent
public import Surfaces.Eff.ClosedResidue
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

/-! # Annihilation by the ideal of a closed divisor -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory Functor.OplaxMonoidal MonoidalPreadditive

namespace Surfaces.Eff

universe u

namespace CartierResidue

variable {X : Scheme.{u}} (I : X.IdealSheafData)

noncomputable abbrev inc : I.sheaf ⟶ 𝟙_ X.Modules := I.sheafι

@[expose] noncomputable def action : tensorLeft I.sheaf ⟶ 𝟭 X.Modules :=
  (curriedTensor X.Modules).map (inc I) ≫ (leftUnitorNatIso X.Modules).hom


theorem ideal_zero : (Scheme.Modules.pullback I.subschemeι).map (inc I) = 0 := by
  rw [← cancel_mono (pullbackObjUnitIso I.subschemeι).hom, zero_comp]
  apply ((pullbackPushforwardAdjunction I.subschemeι).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
    Adjunction.homEquiv_unit, Functor.map_zero, comp_zero, ← I.toPushforwardSubscheme_def]
  exact I.sheafι_toPushforwardSubscheme

theorem annihilate (M : I.subscheme.Modules) :
    (inc I) ▷ (pushforward I.subschemeι).obj M = 0 := by
  let i := I.subschemeι
  let F := Scheme.Modules.pullback i
  let A := (pushforward i).obj M
  have h : F.map (inc I) = 0 := ideal_zero I
  have z : F.map ((inc I) ▷ A) = 0 := by
    rw [← cancel_mono (δ F (𝟙_ X.Modules) A), ← δ_natural_left, h, zero_whiskerRight,
      comp_zero, zero_comp]
  rw [← cancel_mono (λ_ A).hom, zero_comp]
  apply ((pullbackPushforwardAdjunction i).homEquiv (I.sheaf ⊗ A) M).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_zero,
    Functor.map_comp, zero_comp]
  change (F.map (inc I ▷ A) ≫ F.map (λ_ A).hom) ≫ _ = 0
  rw [z, zero_comp, zero_comp]

theorem annihilate_tensor (M : I.subscheme.Modules) :
    (action I).app (I.sheaf ⊗ (pushforward I.subschemeι).obj M) = 0 := by
  let A := (pushforward I.subschemeι).obj M
  have h : (inc I) ▷ A = 0 := annihilate I M
  have mid : (I.sheaf ◁ (inc I)) ▷ A = 0 := by
    rw [← cancel_mono (α_ I.sheaf (𝟙_ X.Modules) A).hom, associator_naturality_middle,
      h, whiskerLeft_zero, comp_zero, zero_comp]
  have sw : (inc I) ▷ I.sheaf ▷ A = 0 := by
    rw [← cancel_epi ((β_ I.sheaf I.sheaf).hom ▷ A), ← comp_whiskerRight,
      ← BraidedCategory.braiding_naturality_right, comp_whiskerRight, mid, zero_comp, comp_zero]
  have z : (inc I) ▷ (I.sheaf ⊗ A) = 0 := by
    rw [← cancel_epi (α_ I.sheaf I.sheaf A).hom, ← associator_naturality_left, sw,
      zero_comp, comp_zero]
  change (inc I) ▷ (I.sheaf ⊗ A) ≫ (λ_ _).hom = 0
  rw [z, zero_comp]


variable {G : X.Modules ⥤ X.Modules} (adj : tensorLeft I.sheaf ⊣ G)

@[expose] noncomputable def inclusion (N : X.Modules) : N ⟶ G.obj N :=
  adj.homEquiv N N ((action I).app N)


theorem no_maps (M : I.subscheme.Modules) (N : X.Modules) [Mono (inclusion I adj N)] :
    Subsingleton ((pushforward I.subschemeι).obj M ⟶ G.obj N) := by
  let A := (pushforward I.subschemeι).obj M
  have := adj.isRightAdjoint
  let D := tensorLeft I.sheaf
  have kill (b : D.obj A ⟶ N) : b ≫ inclusion I adj N = 0 := by
    unfold inclusion
    rw [← adj.homEquiv_naturality_left, (action I).naturality]
    have z : (action I).app (D.obj A) = 0 := annihilate_tensor I M
    rw [z, zero_comp, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  constructor
  intro b c
  apply (adj.homEquiv A N).symm.injective
  rw [← cancel_mono (inclusion I adj N), kill, kill]


set_option maxHeartbeats 600000 in
-- Comparing the two cohomology pairings through the kernel sequence exceeds 200k heartbeats.
/-- The residue of a surface trace gives duality on the closed subscheme.
For a Cartier ideal the right adjoint G twists by the inverse line bundle. -/
theorem adjunction {k : Type u} [Field k] [X.Over (Spec (.of k))] [IsNoetherian X]
    [I.subscheme.Over (Spec (.of k))] [I.subschemeι.IsOver (Spec (.of k))]
    {N : X.Modules} [N.IsFinitePresentation] [(G.obj N).IsFinitePresentation]
    (can : DualizingAt k X 2 N) {W : I.subscheme.Modules} [W.IsFinitePresentation]
    (q : G.obj N ⟶ (pushforward I.subschemeι).obj W)
    (z : inclusion I adj N ≫ q = 0)
    (ex : (ShortComplex.mk _ _ z).ShortExact)
    (present : ∀ M : I.subscheme.Modules, M.IsFinitePresentation →
      ∃ (A : X.Modules) (_ : A.IsFinitePresentation) (p : A ⟶ (pushforward I.subschemeι).obj M),
        Epi p ∧ ∀ x, cohomologyMap p 1 x = 0) :
    DualizingAt k I.subscheme 1 W := by
  obtain ⟨t, dual⟩ := can
  let S := ShortComplex.mk _ _ z
  have : S.X₂.IsFinitePresentation := ‹(G.obj N).IsFinitePresentation›
  have : S.X₃.IsFinitePresentation :=
    show ((pushforward I.subschemeι).obj W).IsFinitePresentation from inferInstance
  have : Mono (inclusion I adj N) := ex.mono_f
  apply transport I.subschemeι (t.comp (cohomologyδBaseLinear k X ex 1 2 rfl))
  intro M fp
  let B := (pushforward I.subschemeι).obj M
  have eq : (fun b : B ⟶ (pushforward I.subschemeι).obj W ↦
      (t.comp (cohomologyδBaseLinear k X ex 1 2 rfl)).comp (cohomologyMapBaseLinear k X b 1)) =
      pairing ex t (M := B) := by
    funext b
    ext x
    rw [pairing_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      cohomologyδBaseLinear_apply, coe_cohomologyMapBaseLinear]
  rw [eq]
  refine ⟨injective (S := S) (M := B) ex t dual (no_maps I adj M N), ?_⟩
  obtain ⟨A, fin, p, epi, kill⟩ := present M fp
  let P := ShortComplex.kernelSequence p
  have pres : P.ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  have : P.X₁.IsFinitePresentation := isFinitePresentation_kernel p
  have ann : (action I).app P.X₃ = 0 := by
    change inc I ▷ B ≫ (λ_ B).hom = 0
    rw [show inc I ▷ B = 0 from annihilate I M, zero_comp]
  exact surjective (S := S) (P := P) ex t dual (action I)
    (fun A ↦ (adj.homEquiv A N).symm)
    (fun u v ↦ adj.homEquiv_naturality_left_symm u v)
    ((adj.homEquiv N N).symm_apply_apply _) pres ann kill

end CartierResidue

end Surfaces.Eff
