/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilEvaluation
public import Surfaces.Eff.TracePowers
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-! # Detecting the zero sheaf on the projective line by two consecutive twists -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace Pencil

private theorem fixed_zero {X : Scheme.{u}} [IsNoetherian X]
    (L : InvertibleSheaf X) (F : X.Modules) [F.IsFinitePresentation]
    (gen : ∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
      IsAffineOpen (L.obj.nonvanishingLocus s))
    (e : L.obj ⊗ F ≅ F) (h : Subsingleton (Cohomology F 0)) : IsZero F := by
  have iso (n : ℕ) : Nonempty (F ⊗ TauCeti.tensorPow L.obj n ≅ F) := by
    induction n with
    | zero =>
      rw [TauCeti.tensorPow_zero]
      exact ⟨ρ_ F⟩
    | succ n ih =>
      rw [TauCeti.tensorPow_succ]
      exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso ((β_ _ _) ≪≫ e) _ ≪≫ ih.some⟩
  obtain ⟨n, σ, _⟩ := (eventually_exists_generatingSections_tensor_tensorPow F gen).exists
  let A : X.Modules := SheafOfModules.free σ.I
  let q : A ⟶ F ⊗ TauCeti.tensorPow L.obj n := σ.π
  let b : A ⟶ F := q ≫ (iso n).some.hom
  have : Epi q := σ.epi
  have : Epi b := by unfold b; infer_instance
  apply (IsZero.iff_id_eq_zero F).mpr
  rw [← cancel_epi b]
  apply F.freeHomEquiv.injective
  funext i
  apply F.sectionsEquivTop.injective
  exact (cohomologyZeroEquiv F).symm.injective (h.elim _ _)

open projectiveLine CartierResidue

variable {K : Type u} [Field K]

theorem line_generators (x : projectiveLine K) :
    ∃ s : Γ((twistOne K).obj, ⊤), x ∈ (twistOne K).obj.nonvanishingLocus s ∧
      IsAffineOpen ((twistOne K).obj.nonvanishingLocus s) := by
  have cov := iSup_basicOpen_coord_eq_top K
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge (show x ∈ ⊤ from trivial))
  have e := Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
    (fun j : ULift.{u} (Fin 2) ↦ coord K j.down) (fun j ↦ coord_mem K j.down)
    (by simpa only [iSup_ulift] using cov) 1 ⟨_, coord_mem K i⟩
  refine ⟨_, e.ge hi, ?_⟩
  exact e.symm ▸ Proj.isAffineOpen_basicOpen _ _ (coord_mem K i) one_pos

/-- Only three vanishings are needed. No torsion-freeness hypothesis is required. -/
theorem zero_of_twists (F : (projectiveLine K).Modules) [F.IsFinitePresentation]
    (h : Subsingleton (Cohomology F 0)) (h' : Subsingleton (Cohomology F 1))
    (ht : Subsingleton (Cohomology ((twistOne K).obj ⊗ F) 0)) : IsZero F := by
  let s := infinitySection K
  let I := s.ker
  let G := (twistOne K).obj ⊗ F
  have : G.IsQuasicoherent := isQuasicoherent_tensorObj _ (twistOne K).obj F
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (inv s.toImage)
  obtain ⟨mono, bij⟩ := point_evaluation s (infinitySection_over K) F h h'
  let u := (pullbackPushforwardAdjunction I.subschemeι).unit.app G
  have z : u = 0 := by
    let P := (Scheme.Modules.pullback I.subschemeι).obj G
    have hz : 𝟙 ((pushforward I.subschemeι).obj P) = 0 := by
      apply generated_closed_affine I.subschemeι P
      intro x
      rw [Hom.id_app, ConcreteCategory.id_apply]
      obtain ⟨y, rfl⟩ := bij.2 x
      have hy : y = 0 := (cohomologyZeroEquiv G).symm.injective (ht.elim _ _)
      rw [hy, map_zero]
    exact (Category.comp_id u).symm.trans (by erw [hz, comp_zero])
  have : Epi ((action I).app G) := (action_exact I G).epi_f z
  have : Mono ((action I).app G) := mono
  have : IsIso ((action I).app G) := isIso_of_mono_of_epi _
  obtain ⟨d⟩ := point_twist s (infinitySection_over K)
  let e : G ≅ F := (asIso ((action I).app G)).symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso d F ≪≫ λ_ F
  exact fixed_zero _ _ line_generators e h

end Pencil

end Surfaces.Eff
