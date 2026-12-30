/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberGeneration
public import Surfaces.Eff.RationalDuality

/-! # Lifting from the exceptional scheme by successive restriction kernels -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {X Y Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem closed_restriction_epi (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((pullbackPushforwardAdjunction i).unit.app M) := by
  apply Hom.epi_of_surjective_on_affineOpens
  intro U aff
  let V := i ⁻¹ᵁ U
  let P := (pullback i).obj M
  let _ : Algebra Γ(X, U) Γ(Z, V) := (i.appLE U V le_rfl).hom.toAlgebra
  let _ : Module Γ(X, U) Γ(P, V) := Module.compHom _ (algebraMap Γ(X, U) Γ(Z, V))
  have : IsScalarTower Γ(X, U) Γ(Z, V) Γ(P, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  let φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(P, V) :=
    { toFun := i.pullbackSectionsLE M U V le_rfl
      map_add' := map_add _
      map_smul' := (i.pullbackSectionsLE M U V le_rfl).map_smulₛₗ }
  have base := i.isBaseChange_pullbackSectionsLE M aff (aff.preimage i) le_rfl
    (fun _ ↦ rfl) φ fun _ ↦ rfl
  have onto : Function.Surjective (algebraMap Γ(X, U) Γ(Z, V)) := by
    change Function.Surjective (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom
    rw [Scheme.Hom.appLE_eq_app]
    exact i.app_surjective U aff
  have sur : Function.Surjective φ := by
    intro s
    induction s using base.inductionOn with
    | tmul x => exact ⟨x, rfl⟩
    | smul r x ih =>
      obtain ⟨a, rfl⟩ := onto r
      obtain ⟨t, rfl⟩ := ih
      exact ⟨a • t, φ.map_smul a t⟩
    | add x y hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨s + t, φ.map_add s t⟩
  intro s
  obtain ⟨t, ht⟩ := sur s
  refine ⟨t, ?_⟩
  change i.pullbackSectionsLE M U (i ⁻¹ᵁ U) le_rfl t = _ at ht
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_apply] at ht
  exact ht

/-- Vanishing on the fiber gives vanishing of its direct image on every
neighbourhood containing it. -/
theorem fiber_pushforward_one (V : X.Opens) (le : ⊤ ≤ i ⁻¹ᵁ V)
    (P : Z.Modules) [P.IsQuasicoherent] (van : Subsingleton (Cohomology P 1)) :
    Subsingleton (Cohomology (((pushforward i).obj P).restrict V.ι) 1) := by
  apply (ProperExcision.restrict_subsingleton _ _ _).mp
  let e := (i.cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage P
    (i.isZero_higherDirectImage_succ_of_isAffineHom P) 1).app (.op V)
  have v : Subsingleton (cohomologyOn P 1 (i ⁻¹ᵁ V)) := by
    rw [top_unique le]
    exact @Equiv.subsingleton _ _ (cohomologyOnTopIso P 1).addCommGroupIsoToAddEquiv.toEquiv van
  exact @Equiv.subsingleton _ _ e.addCommGroupIsoToAddEquiv.toEquiv v

/-- Iteration uses actual kernels even when the dualizing sheaf is not a line. -/
noncomputable def vanishingOrder (M : X.Modules) : ℕ → X.Modules
  | 0 => M
  | n + 1 => Limits.kernel ((pullbackPushforwardAdjunction i).unit.app (vanishingOrder M n))

variable [IsLocallyNoetherian X] (V : X.Opens) (le : ⊤ ≤ i ⁻¹ᵁ V)
    (M : X.Modules) [M.IsFinitePresentation]

theorem vanishingOrder_fp (n : ℕ) : (vanishingOrder i M n).IsFinitePresentation := by
  induction n with
  | zero => exact ‹M.IsFinitePresentation›
  | succ n ih =>
    let P := vanishingOrder i M n
    let a : P ⟶ (pushforward i).obj ((pullback i).obj P) :=
      (pullbackPushforwardAdjunction i).unit.app P
    exact isFinitePresentation_kernel a

include le in
theorem exceptional_descent
    (layers : ∀ n, Subsingleton (Cohomology ((pullback i).obj (vanishingOrder i M n)) 1))
    (high : ∃ d : ℕ, 1 ≤ d ∧
      Subsingleton (Cohomology ((vanishingOrder i M d).restrict V.ι) 1)) :
    Subsingleton (Cohomology (M.restrict V.ι) 1) ∧
      Function.Surjective (i.pullbackSectionsLE M V ⊤ le) := by
  obtain ⟨d, hd, last⟩ := high
  have down (n : ℕ) (hn : n ≤ d) :
      Subsingleton (Cohomology ((vanishingOrder i M n).restrict V.ι) 1) := by
    induction hn using Nat.decreasingInduction with
    | self => exact last
    | of_succ n _ ih =>
      have := vanishingOrder_fp i M n
      let P := vanishingOrder i M n
      let a : P ⟶ (pushforward i).obj ((pullback i).obj P) :=
        (pullbackPushforwardAdjunction i).unit.app P
      have ex : (ShortComplex.kernelSequence a).ShortExact :=
        .mk' (ShortComplex.kernelSequence_exact _) inferInstance (closed_restriction_epi i P)
      exact subsingleton_cohomology_X₂ (ex.map_of_exact (restrictFunctor V.ι)) 1 ih
        (fiber_pushforward_one i V le ((pullback i).obj P) (layers n))
  refine ⟨down 0 (Nat.zero_le _), ?_⟩
  let a := (pullbackPushforwardAdjunction i).unit.app M
  have ex : (ShortComplex.kernelSequence a).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance (closed_restriction_epi i M)
  have sur : Function.Surjective (a.app V) :=
    CategoryTheory.Sheaf.H'.g_hom_app_surjective (shortExact_map_toSheaf ex) V
      ((ProperExcision.restrict_subsingleton (Limits.kernel a) V 1).mpr (down 1 hd))
  have : IsIso (homOfLE le) := by
    refine ⟨homOfLE le_top, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  intro s
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (((pullback i).obj M).presheaf.map (homOfLE le).op)).surjective s
  obtain ⟨r, hr⟩ := sur t
  refine ⟨r, ?_⟩
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  exact congrArg _ hr

end Surfaces.Eff
