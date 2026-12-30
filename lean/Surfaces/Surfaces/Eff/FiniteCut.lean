/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AdjointGeneration
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction

/-! # Generation and acyclicity on a finite cut -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {X Z : Scheme.{u}}

private theorem map_section {M N : X.Modules} (a : M ⟶ N)
    {U V : X.Opens} (le : V ≤ U) (s : Γ(M, U)) :
    a.app V (M.presheaf.map (homOfLE le).op s) =
      N.presheaf.map (homOfLE le).op (a.app U s) := by
  have h := congr($(a.mapPresheaf.naturality (homOfLE le).op) s)
  simp only [ConcreteCategory.comp_apply, mapPresheaf_app] at h
  exact h

theorem generated_closed_affine (i : Z ⟶ X) [IsClosedImmersion i] [IsAffine Z]
    (P : Z.Modules) [P.IsQuasicoherent] : GeneratedBySections ((pushforward i).obj P) := by
  intro Q a kill
  let M := (pushforward i).obj P
  have vanish (U : X.Opens) (aff : IsAffineOpen U) (s : Γ(P, i ⁻¹ᵁ U)) :
      a.app U s = 0 := by
    let V := i ⁻¹ᵁ U
    let _ := (Z.presheaf.map V.leTop.op).hom.toAlgebra
    let _ : Module Γ(Z, ⊤) Γ(P, V) := Module.compHom _ (algebraMap Γ(Z, ⊤) Γ(Z, V))
    have : IsScalarTower Γ(Z, ⊤) Γ(Z, V) Γ(P, V) := .of_algebraMap_smul fun _ _ ↦ rfl
    have base := P.isBaseChange_sectionsRestrictionLinearMap (isAffineOpen_top Z)
      (aff.preimage i) (show V ≤ ⊤ from le_top) (fun _ ↦ rfl)
    induction s using base.inductionOn with
    | tmul x =>
      erw [sectionsRestrictionLinearMap_apply]
      change a.app U (M.presheaf.map U.leTop.op x) = 0
      refine (map_section a (show U ≤ ⊤ from le_top) x).trans ?_
      erw [kill, map_zero]
    | smul r x ih =>
      obtain ⟨c, rfl⟩ := i.app_surjective U aff r
      change a.app U (c • (show Γ(M, U) from x)) = 0
      rw [a.app_smul, ih, smul_zero]
    | add x y hx hy =>
      change a.app U ((show Γ(M, U) from x) + (show Γ(M, U) from y)) = 0
      rw [map_add, hx, hy, add_zero]
  apply Scheme.Modules.hom_ext
  intro U
  rw [Hom.zero_app]
  ext s
  change a.app U s = 0
  apply sections_ext_of_isAffineOpen
  intro V aff le
  rw [← map_section, map_zero]
  exact vanish V aff _

theorem finite_cut_properties (i : Z ⟶ X) [IsClosedImmersion i] [IsAffine Z]
    (P : Z.Modules) [P.IsQuasicoherent] {Q : X.Modules} (e : Q ≅ (pushforward i).obj P) :
    GeneratedBySections Q ∧ Subsingleton (Cohomology Q 1) := by
  constructor
  · intro T b kill
    have zero : e.inv ≫ b = 0 := by
      apply generated_closed_affine i P
      intro x
      rw [Hom.comp_app, ConcreteCategory.comp_apply, kill]
    rwa [← cancel_epi e.inv, Limits.comp_zero]
  · have van := subsingleton_cohomology_succ_of_isAffine P 0
    let d := (cohomologyFunctor _ 1).mapIso e ≪≫ i.cohomologyPushforwardIsoOfIsAffineHom P 1
    exact @Equiv.subsingleton _ _ d.addCommGroupIsoToAddEquiv.toEquiv van

theorem generated_of_evaluation {F : X.Modules}
    (test : ∀ (A : X.Modules) [A.IsQuasicoherent] (b : A ⟶ F),
      Function.Surjective (b.app ⊤) → Epi b) : GeneratedBySections F := by
  let A : X.Modules := SheafOfModules.free (↥Γ(F, ⊤))
  let b : A ⟶ F := F.freeHomEquiv.symm fun x ↦ F.sectionsEquivTop.symm x
  have : A.IsQuasicoherent := by unfold A; infer_instance
  have epi := test A b fun s ↦ ⟨_, F.app_freeHomEquiv_symm_freeSection id s⟩
  intro T q kill
  rw [← cancel_epi b]
  apply T.freeHomEquiv.injective
  funext s
  apply T.sectionsEquivTop.injective
  let x := F.sectionsEquivTop (F.freeHomEquiv b s)
  have ev (p : F ⟶ T) : T.sectionsEquivTop (T.freeHomEquiv (b ≫ p) s) = p.app ⊤ x :=
    (congrArg T.sectionsEquivTop (SheafOfModules.freeHomEquiv_comp_apply b p s)).trans
      (F.sectionsEquivTop_sectionsMap p _)
  refine (ev q).trans ((kill x).trans ?_)
  symm
  refine (ev 0).trans ?_
  rw [Hom.zero_app]
  rfl

/-- A morphism is surjective if its pullback to some cut through each point is. -/
theorem epi_by_cuts [CompactSpace X] {A F : X.Modules} [A.IsQuasicoherent] [F.IsQuasicoherent]
    [F.IsFiniteType]
    (b : A ⟶ F) (cuts : ∀ x : X, IsClosed {x} → ∃ (D : Scheme.{u}) (i : D ⟶ X),
      x ∈ Set.range i ∧ Epi ((pullback i).map b)) : Epi b := by
  have := isQuasicoherent_cokernel b
  have := isFiniteType_cokernel b
  apply Abelian.epi_of_cokernel_π_eq_zero
  suffices h : Limits.IsZero (Limits.cokernel b) from h.eq_of_tgt _ _
  apply (Surfaces.Eff.fitting_zero _).mp
  let C := ((Limits.cokernel b).fittingIdeal
    (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0).support
  change C = ⊥
  rw [← TopologicalSpace.Closeds.coe_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro ne
  obtain ⟨x, hx, cl⟩ := C.isClosed.exists_closed_singleton ne
  obtain ⟨D, i, ⟨z, rfl⟩, epi⟩ := cuts x cl
  exact epi_off_support i b epi z hx

section

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [IsLocallyNoetherian X]

/-- A cut by a section of the twisting line, described by the resulting
restriction sequence. Purity means that no nonzero subobject of the middle
term injects into the finite quotient. -/
structure AdjointCut (W F : X.Modules) (i : Z ⟶ X) where
  inc : W ⟶ F
  zero : inc ≫ (pullbackPushforwardAdjunction i).unit.app F = 0
  exact : (ShortComplex.mk inc ((pullbackPushforwardAdjunction i).unit.app F) zero).ShortExact
  pure : ∀ (P : X.Modules) (b : P ⟶ F),
    Mono (b ≫ (pullbackPushforwardAdjunction i).unit.app F) → b = 0

variable {W F : X.Modules} [W.IsFinitePresentation] [F.IsFinitePresentation]

theorem generate_by_adjoint_cuts [CompactSpace X] (can : DualizingAt k X 1 W)
    (one : Module.finrank k (Cohomology W 1) = 1)
    (cuts : ∀ x : X, IsClosed {x} → ∃ (D : Scheme.{u}) (i : D ⟶ X),
      IsAffine D ∧ IsClosedImmersion i ∧
      x ∈ Set.range i ∧ Nonempty (AdjointCut W F i) ∧
      2 ≤ Module.finrank k (Cohomology ((pushforward i).obj ((pullback i).obj F)) 0)) :
    GeneratedBySections F := by
  apply generated_of_evaluation
  intro A qc b sur
  apply epi_by_cuts
  intro x cl
  obtain ⟨D, i, aff, closed, mem, ⟨cut⟩, two⟩ := cuts x cl
  refine ⟨D, i, mem, ?_⟩
  let adj := pullbackPushforwardAdjunction i
  let P := (pullback i).obj F
  let Q := (pushforward i).obj P
  let g : F ⟶ Q := adj.unit.app F
  let S := ShortComplex.mk cut.inc g cut.zero
  have qcQ : S.X₃.IsQuasicoherent := inferInstanceAs Q.IsQuasicoherent
  have fpW : S.X₁.IsFinitePresentation := ‹W.IsFinitePresentation›
  have fpF : S.X₂.IsFinitePresentation := ‹F.IsFinitePresentation›
  have epi : Epi (b ≫ g) := AdjointGeneration.generate_cut (S := S) cut.exact can one two
    cut.pure (generated_closed_affine i P) b sur
  have ep : Epi ((pullback i).map b ≫ (pullback i).map g) := by
    rw [← Functor.map_comp]
    infer_instance
  have retract : (pullback i).map g ≫ adj.counit.app P = 𝟙 _ := adj.left_triangle_components F
  have e : ((pullback i).map b ≫ (pullback i).map g) ≫ adj.counit.app P =
      (pullback i).map b := by rw [Category.assoc, retract, Category.comp_id]
  have : Epi (adj.counit.app P) := epi_of_epi_fac retract
  rw [← e]
  infer_instance

omit [IsLocallyNoetherian X] in
theorem AdjointCut.vanish {i : Z ⟶ X} [IsClosedImmersion i] [IsAffine Z]
    (cut : AdjointCut W F i) (can : DualizingAt k X 1 W)
    (one : Module.finrank k (Cohomology W 1) = 1)
    (nz : (pullbackPushforwardAdjunction i).unit.app F ≠ 0) :
    Subsingleton (Cohomology F 1) := by
  let P := (pullback i).obj F
  let Q := (pushforward i).obj P
  let g : F ⟶ Q := (pullbackPushforwardAdjunction i).unit.app F
  let S := ShortComplex.mk cut.inc g cut.zero
  have fpW : S.X₁.IsFinitePresentation := ‹W.IsFinitePresentation›
  have fpF : S.X₂.IsFinitePresentation := ‹F.IsFinitePresentation›
  exact AdjointGeneration.vanish (S := S) cut.exact can one cut.pure nz
    (finite_cut_properties i P (Iso.refl Q)).2

end

end Surfaces.Eff
