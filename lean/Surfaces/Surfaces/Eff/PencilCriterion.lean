/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilDetection

/-! # Recognizing isomorphisms between acyclic sheaves on the projective line -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace Pencil

variable {K : Type u} [Field K]

open projectiveLine CartierResidue

theorem twist_one_vanish (F : (projectiveLine K).Modules) [F.IsQuasicoherent]
    (h : Subsingleton (Cohomology F 0)) (h' : Subsingleton (Cohomology F 1)) :
    Subsingleton (Cohomology ((twistOne K).obj ⊗ F) 1) := by
  let s := infinitySection K
  let I := s.ker
  let G := (twistOne K).obj ⊗ F
  have : G.IsQuasicoherent := isQuasicoherent_tensorObj _ (twistOne K).obj F
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (inv s.toImage)
  obtain ⟨mono, _⟩ := point_evaluation s (infinitySection_over K) F h h'
  have ex : (ShortComplex.mk _ _ (action_zero I G)).ShortExact :=
    { exact := action_exact I G, mono_f := mono, epi_g := closed_restriction_epi _ _ }
  obtain ⟨d⟩ := point_twist s (infinitySection_over K)
  let e : I.sheaf ⊗ G ≅ F := (α_ _ _ _).symm ≪≫ whiskerRightIso d F ≪≫ λ_ F
  exact subsingleton_cohomology_X₂ ex 1
    (@Equiv.subsingleton _ _
      ((cohomologyFunctor _ 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv h')
    (finite_cut_properties I.subschemeι ((Scheme.Modules.pullback I.subschemeι).obj G)
      (Iso.refl _)).2

variable {X : Scheme.{u}}

private theorem zero_right {S : ShortComplex X.Modules} (ex : S.ShortExact)
    (h : Subsingleton (Cohomology S.X₁ 1)) (sur : Function.Surjective (S.f.app ⊤)) :
    Subsingleton (Cohomology S.X₃ 0) := by
  suffices ∀ x : Γ(S.X₃, ⊤), x = 0 by
    exact ⟨fun a b ↦ (cohomologyZeroEquiv _).injective ((this _).trans (this _).symm)⟩
  intro x
  obtain ⟨y, rfl⟩ := sections_surjective ex h x
  obtain ⟨z, rfl⟩ := sur y
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, S.zero, Hom.zero_app]
  rfl

private theorem zero_left {S : ShortComplex X.Modules} (ex : S.ShortExact)
    (inj : Function.Injective (S.g.app ⊤)) : Subsingleton (Cohomology S.X₁ 0) := by
  have := ex.mono_f
  constructor
  intro a b
  apply (cohomologyZeroEquiv _).injective
  apply sections_injective S.f
  apply inj
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app,
    S.zero, Hom.zero_app]
  rfl

/-- Testing a map on the sections of its first twist suffices for acyclic sheaves. -/
theorem iso_of_twist {A B : (projectiveLine K).Modules}
    [A.IsFinitePresentation] [B.IsFinitePresentation] (f : A ⟶ B)
    (ha : Subsingleton (Cohomology A 0)) (ha' : Subsingleton (Cohomology A 1))
    (hb : Subsingleton (Cohomology B 0)) (hb' : Subsingleton (Cohomology B 1))
    (bij : Function.Bijective (((twistOne K).obj ◁ f).app ⊤)) : IsIso f := by
  let p := Abelian.factorThruImage f
  let i := Abelian.image.ι f
  have : (Abelian.image f).IsFinitePresentation := isFinitePresentation_kernel _
  have : (kernel p).IsQuasicoherent := isQuasicoherent_kernel p
  have hi : Subsingleton (Cohomology (Abelian.image f) 0) :=
    (cohomologyMap_injective i).subsingleton
  have hi' : Subsingleton (Cohomology (Abelian.image f) 1) :=
    subsingleton_cohomology_X₃ (TauCeti.kernelSequence_shortExact p) 1 2 rfl ha'
      (subsingleton_cohomology_of_two_le_of_isCurveOver K (kernel p) 2 le_rfl)
  have ex := TauCeti.kernelSequence_shortExact (cokernel.π f)
  have : (cokernel f).IsFinitePresentation := isFinitePresentation_cokernel f
  have z : IsZero (cokernel f) := by
    apply zero_of_twists
    · apply zero_right ex hi'
      intro x
      exact ⟨0, (cohomologyZeroEquiv B).symm.injective (hb.elim _ _)⟩
    · exact subsingleton_cohomology_X₃ ex 1 2 rfl hb'
        (subsingleton_cohomology_of_two_le_of_isCurveOver K (Abelian.image f) 2 le_rfl)
    · apply zero_right (shortExact_map_tensorLeft (twistOne K).obj ex)
        (twist_one_vanish (Abelian.image f) hi hi')
      intro x
      obtain ⟨y, rfl⟩ := bij.2 x
      refine ⟨((twistOne K).obj ◁ p).app ⊤ y, ?_⟩
      change ((twistOne K).obj ◁ i).app ⊤ _ = _
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, ← whiskerLeft_comp,
        show p ≫ i = f from Abelian.image.fac f]
  have : Epi f := Abelian.epi_of_cokernel_π_eq_zero f (z.eq_of_tgt _ _)
  have ker := TauCeti.kernelSequence_shortExact f
  have : (kernel f).IsFinitePresentation := isFinitePresentation_kernel f
  have z' : IsZero (kernel f) := zero_of_twists _
    ((cohomologyMap_injective (kernel.ι f)).subsingleton)
    (subsingleton_cohomology_X₁ ker 0 1 rfl hb ha')
    (zero_left (shortExact_map_tensorLeft (twistOne K).obj ker) bij.1)
  have : Mono f := Abelian.mono_of_kernel_ι_eq_zero f (z'.eq_of_src _ _)
  exact isIso_of_mono_of_epi f

end Pencil

end Surfaces.Eff
