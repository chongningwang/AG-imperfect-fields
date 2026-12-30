/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilCover

/-! # Two generators of the exceptional line over an infinite ground field -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open Scheme.IdealSheafData

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

namespace BlowupChart

theorem affine_section (I : Y.IdealSheafData) [IsIntegral Y] [IsIntegral I.blowup]
    [IsDominant I.blowupToBase] (U : Y.Opens) (hU : IsAffineOpen U)
    (sur : Set.SurjOn (I.blowupToBase.app U) (↑(I.ideal ⟨U, hU⟩))
      (↑((I.comap I.blowupToBase).sections (I.blowupToBase ⁻¹ᵁ U)))) :
    let L := I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    ∀ s : Γ(L.obj, I.blowupToBase ⁻¹ᵁ U), IsAffineOpen (L.obj.nonvanishingLocus s) := by
  intro L t
  let f := I.blowupToBase
  let J := I.comap f
  let V := f ⁻¹ᵁ U
  have e : L.obj = J.sheaf := I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf_obj
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible I.blowup J.sheaf :=
    e ▸ L.property
  have hr : L.obj.nonvanishingLocus t ∈ Set.range (L.obj.nonvanishingLocus (U := V)) :=
    ⟨t, rfl⟩
  rw [range_nonvanishingLocus_eq_of_iso (eqToIso e)] at hr
  obtain ⟨s, hs⟩ := hr
  rw [← hs]
  obtain ⟨a, ha, eq⟩ := sur (J.sheafι_app_mem V s)
  by_cases ne : a = 0
  · subst a
    have z : s = 0 := J.sheafι_app_injective V (eq.symm.trans
      ((map_zero _).trans (map_zero _).symm))
    rw [z, nonvanishingLocus_zero]
    exact isAffineOpen_bot _
  let W := (chart I hU (a := a) ha).opensRange
  have le := chart_le I hU (a := a) ha
  have sub : J.sheaf.nonvanishingLocus s ≤ W := by
    intro x hx
    obtain ⟨D, hd, mem, inside⟩ := exists_isAffineOpen_mem_and_subset hx
    have : Nonempty D := ⟨⟨x, mem⟩⟩
    have dv := inside.trans (J.sheaf.nonvanishingLocus_le s)
    have gen := (generator_iff J s hd dv).mp inside
    rw [← eq, ideal_comap_of_le I f ⟨U, hU⟩ ⟨D, hd⟩ dv] at gen
    exact le_of_span I hU (a := a) ha hd dv ne gen mem
  have aff : IsAffineOpen W := isAffineOpen_opensRange (chart I hU (a := a) ha)
  have h := aff.nonvanishingLocus (M := J.sheaf) (J.sheaf.presheaf.map (homOfLE le).op s)
  rwa [nonvanishingLocus_map, inf_eq_right.mpr sub] at h

end BlowupChart

theorem RationalModel.exceptional_pencil_cover [Infinite k]
    (h : RationalModel (Y ↘ Spec (.of k))) (y : Y) (cl : IsClosed {y})
    (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let i := B.subschemeι ≫ V.ι
    let L := J.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    let P := (InvertibleSheaf.pullback i).obj L
    ∃ a b : Γ(P.obj, ⊤), P.obj.nonvanishingLocus a ⊔ P.obj.nonvanishingLocus b = ⊤ ∧
      IsAffineOpen (P.obj.nonvanishingLocus a) ∧ IsAffineOpen (P.obj.nonvanishingLocus b) := by
  intro J f V B i L P
  obtain ⟨m, z⟩ := h.point y cl
  have := h.integral
  have := h.normal
  have := h.proper
  have := z.integral
  let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
  have := point_maximal y cl U hy
  let _ := Ideal.Quotient.field (J.ideal U)
  let K := Γ(Y, U.val) ⧸ J.ideal U
  obtain ⟨es, proper, dim, _⟩ := h.exceptional_duality y cl U hy
  have := isNoetherian_of_finiteType (B.subscheme ↘ Spec (.of K))
  have sub : ((J.comap f).support : Set J.blowup) ⊆ V := by
    have eq : (J.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
      (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
    rw [support_comap]
    intro x hx
    change f x ∈ (J.support : Set Y) at hx
    rw [eq, Set.mem_singleton_iff] at hx
    exact show f x ∈ U.val from hx.symm ▸ hy
  have : IsClosedImmersion i := restricted_closed (J.comap f) V sub
  have sur := rational_point_blowup_sections (k := k) h.dim h.rational y cl U 1
  dsimp only at sur
  rw [pow_one, pow_one] at sur
  apply Pencil.cover L i k (U := V) dim _ (BlowupChart.affine_section J U.val U.property sur.surjOn)
  intro x
  obtain ⟨s, mem, _⟩ := BlowupChart.local_sections J U.val U.property (i x)
    (B.subschemeι x).property
  exact ⟨s, mem⟩

end Surfaces.Eff
