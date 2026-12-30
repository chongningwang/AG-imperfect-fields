/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoublePointDescent
public import TauCeti.RingTheory.RegularLocalRing.J2
import all Surfaces.Eff.GraphCenters

/-! # Singular points before and after a point blowup -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Excellence

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

@[expose] def singularSet (X : Scheme.{u}) : Set X :=
  {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

/-- Regularity is open on a scheme locally of finite type over a J-2 field. -/
theorem singularSet_closed [IsJ2 k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    IsClosed (singularSet X) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨U, aff, mem, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let _ := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := f.finiteType_ΓSpecIso_inv_comp_appLE aff
  let V := aff.primeIdealOf ⁻¹' regularLocus Γ(X, U)
  have op : IsOpen V := (IsJ2.isOpen_regularLocus_of_finiteType (R := k) (B := Γ(X, U))).preimage
    aff.isoSpec.hom.continuous
  have test (y : U) : y ∈ V ↔ IsRegularLocalRing (X.presheaf.stalk y.val) := by
    let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf y
    have := aff.isLocalization_stalk y
    exact mem_regularLocus_iff_of_isLocalization (p := aff.primeIdealOf y) _
  refine ⟨Subtype.val '' V, ?_, U.isOpen.isOpenMap_subtypeVal V op,
    ⟨⟨x, mem⟩, (test _).mpr (not_not.mp hx), rfl⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact fun bad ↦ bad ((test y).mp hy)

theorem RationalModel.singular_finite [IsJ2 k] {f : X ⟶ Spec (.of k)} (h : RationalModel f) :
    (singularSet X).Finite := by
  have := h.proper
  have := isNoetherian_of_finiteType f
  exact finite_closed_points (singularSet_closed f) fun x hx ↦ h.singular_closed x hx

/-- Away from the centre, singular points correspond bijectively and
their local rings are isomorphic. -/
theorem singular_blowup_away {f : X ⟶ Spec (.of k)} (h : RationalModel f)
    (x : X) (cl : IsClosed {x}) :
    let J := (X.fromSpecResidueField x).ker
    let g := J.blowupToBase
    let S := {z : J.blowup | z ∈ singularSet J.blowup ∧ g z ≠ x}
    Set.BijOn g S (singularSet X \ {x}) ∧
      ∀ z ∈ S, IsIso (g.stalkMap z) := by
  intro J g S
  have := (h.point x cl).1
  have away (y : X) (ne : y ≠ x) : y ∈ g.isoLocus := by
    have le : (J.support.compl : X.Opens) ≤ g.isoLocus := g.le_isoLocus_iff.mpr inferInstance
    have eq : (J.support : Set X) = {x} := (X.fromSpecResidueField x).support_ker.trans
      (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
    apply le
    change y ∉ (J.support : Set X)
    rwa [eq, Set.mem_singleton_iff]
  have iso (z : J.blowup) (ne : g z ≠ x) := stalk_iso g z (away _ ne)
  refine ⟨⟨?_, ?_, ?_⟩, fun z hz ↦ iso z hz.2⟩
  · intro z hz
    have := iso z hz.2
    refine ⟨fun reg ↦ hz.1 ?_, hz.2⟩
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.stalkMap z)).commRingCatIsoToRingEquiv
  · intro z hz w hw eq
    let a : g ⁻¹ᵁ g.isoLocus := ⟨z, away _ hz.2⟩
    let b : g ⁻¹ᵁ g.isoLocus := ⟨w, away _ hw.2⟩
    have ab : a = b := by
      apply (g ∣_ g.isoLocus).homeomorph.injective
      apply Subtype.ext
      exact (morphismRestrict_base_coe g g.isoLocus a).trans
        (eq.trans (morphismRestrict_base_coe g g.isoLocus b).symm)
    exact congrArg Subtype.val ab
  · intro y hy
    obtain ⟨z, rfl⟩ := g.surjective y
    have := iso z hy.2
    refine ⟨z, ⟨fun reg ↦ hy.1 ?_, hy.2⟩, rfl⟩
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.stalkMap z)).commRingCatIsoToRingEquiv.symm

end Surfaces.Eff
