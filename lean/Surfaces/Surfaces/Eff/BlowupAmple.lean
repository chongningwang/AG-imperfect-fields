/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupChartSpan
public import Surfaces.Eff.AmpleTwist

/-! # Ampleness on a blowup from the exceptional ideal -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.IdealSheafData
open Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

namespace BlowupChart

variable {X Y : Scheme.{u}}

theorem generator_iff (J : X.IdealSheafData)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X J.sheaf]
    {U V : X.Opens} (s : Γ(J.sheaf, U)) (hV : IsAffineOpen V) (le : V ≤ U) :
    V ≤ J.sheaf.nonvanishingLocus s ↔
      J.ideal ⟨V, hV⟩ ≤ Ideal.span {X.presheaf.map (homOfLE le).op (J.sheafι.app U s)} := by
  let t := J.sheaf.presheaf.map (homOfLE le).op s
  rw [← sheafι_app_map, ← sections_eq_ideal]
  have eq : J.sheaf.nonvanishingLocus t = V ⊓ J.sheaf.nonvanishingLocus s :=
    nonvanishingLocus_map _ _
  constructor
  · intro h a ha
    have gen : V ≤ J.sheaf.nonvanishingLocus t := (le_inf le_rfl h).trans eq.ge
    obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen (J.sectionMk a ha)
    refine Ideal.mem_span_singleton'.mpr ⟨r, ?_⟩
    exact (J.sheafι.app_smul r t).symm.trans
      ((congrArg (J.sheafι.app V) hr).trans (J.sheafι_app_sectionMk a ha))
  intro h x hx
  obtain ⟨u, hu⟩ := exists_mem_nonvanishingLocus_of_isAffineOpen J.sheaf hV hx
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (J.sheafι_app_mem V u))
  have he : r • t = u := J.sheafι_app_injective V ((J.sheafι.app_smul r t).trans hr)
  rw [← he, nonvanishingLocus_smul, eq] at hu
  exact hu.2.2

variable (I : Y.IdealSheafData) [IsIntegral Y] [IsIntegral I.blowup]
    [IsDominant I.blowupToBase]

theorem chart_locus {U : Y.Opens} (hU : IsAffineOpen U) {a : Γ(Y, U)}
    (ha : a ∈ I.ideal ⟨U, hU⟩) (ne : a ≠ 0) :
    let L := I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    ∃ s : Γ(L.obj, I.blowupToBase ⁻¹ᵁ U),
      L.obj.nonvanishingLocus s = (chart I hU ha).opensRange := by
  intro L
  let f := I.blowupToBase
  let J := I.comap f
  have e : L.obj = J.sheaf := I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf_obj
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible I.blowup J.sheaf :=
    e ▸ L.property
  change _ ∈ Set.range (L.obj.nonvanishingLocus (U := f ⁻¹ᵁ U))
  rw [range_nonvanishingLocus_eq_of_iso (eqToIso e)]
  have mem := I.app_mem_sections_comap f ((I.sections_eq_ideal ⟨U, hU⟩).symm ▸ ha :
    a ∈ I.sections U)
  let s := J.sectionMk (f.app U a) mem
  have crit {V : I.blowup.Opens} (hV : IsAffineOpen V) (le : V ≤ f ⁻¹ᵁ U) :
      V ≤ J.sheaf.nonvanishingLocus s ↔
        (I.ideal ⟨U, hU⟩).map (f.appLE U V le).hom ≤ Ideal.span {f.appLE U V le a} := by
    rw [generator_iff J s hV le,
      show J.sheafι.app _ s = f.app U a from J.sheafι_app_sectionMk _ mem,
      ideal_comap_of_le I f ⟨U, hU⟩ ⟨V, hV⟩ le]
    rfl
  refine ⟨s, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨V, hV, memV, sub⟩ := exists_isAffineOpen_mem_and_subset hx
    have : Nonempty V := ⟨⟨x, memV⟩⟩
    have le := sub.trans (J.sheaf.nonvanishingLocus_le s)
    exact le_of_span I hU ha hV le ne ((crit hV le).mp sub) memV
  have le := chart_le I hU ha
  have aff := isAffineOpen_opensRange (chart I hU ha)
  exact (crit aff le).mpr (span_of_le I hU ha aff le le_rfl)

theorem local_sections (U : Y.Opens) (hU : IsAffineOpen U) (x : I.blowup)
    (hx : x ∈ I.blowupToBase ⁻¹ᵁ U) :
    let L := I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    ∃ s : Γ(L.obj, I.blowupToBase ⁻¹ᵁ U), x ∈ L.obj.nonvanishingLocus s ∧
      IsAffineOpen (L.obj.nonvanishingLocus s) := by
  have range : x ∈ Set.range (I.blowupChart hU) := by
    rw [← Scheme.Hom.coe_opensRange, I.opensRange_blowupChart]
    exact hx
  obtain ⟨p, rfl⟩ := range
  let J := I.ideal ⟨U, hU⟩
  let S : Set Γ(Y, U) := (J : Set Γ(Y, U)) \ {0}
  have gen : Ideal.span (Set.range ((↑) : S → Γ(Y, U))) = J := by
    unfold S
    rw [Subtype.range_coe, Ideal.span_sdiff_singleton_zero, Ideal.span_eq]
  have cover := iSup_opensRange_affineBlowupι gen
  obtain ⟨⟨a, ha, ne⟩, q, rfl⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover.ge (Set.mem_univ p))
  obtain ⟨s, eq⟩ := chart_locus I hU (a := a) ha ne
  exact ⟨s, eq.symm ▸ (show _ ∈ (chart I hU (a := a) ha).opensRange from ⟨q, rfl⟩),
    eq.symm ▸ isAffineOpen_opensRange (chart I hU (a := a) ha)⟩

end BlowupChart

/-- The exceptional ideal, twisted by a sufficiently high power of a
pullback from the base, gives an ample line on the blowup. -/
theorem blowup_ample {Y : Scheme.{u}} [IsNoetherian Y] [IsIntegral Y]
    (I : Y.IdealSheafData) (nz : I ≠ ⊥) (amp : HasAmpleLine Y) :
    HasAmpleLine I.blowup := by
  have := blowup_nonzero I nz
  have := PointBlowup.reduced I
  have := (IsModification.birational I.blowupToBase).irreducibleSpace
  have := isIntegral_of_irreducibleSpace_of_isReduced I.blowup
  have := isNoetherian_of_finiteType I.blowupToBase
  exact ample_from_local_sections I.blowupToBase amp
    I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf (BlowupChart.local_sections I)

end Surfaces.Eff
