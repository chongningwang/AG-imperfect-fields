/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilAvoidance

/-! # Restricting a two-section cover from a neighborhood -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

namespace Pencil

variable {X Z : Scheme.{u}} (L : InvertibleSheaf X) {U : X.Opens}
  (f : Z ⟶ X) [IsAffineHom f]

theorem locus (gen : ∀ z : Z, ∃ e : Γ(L.obj, U), f z ∈ L.obj.nonvanishingLocus e)
    (s : Γ(L.obj, U)) (aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    ((pullback f).obj L.obj).nonvanishingLocus (f.pullbackSections L.obj U s) =
      f ⁻¹ᵁ L.obj.nonvanishingLocus s := by
  apply le_antisymm
  · intro z hz
    obtain ⟨e, he⟩ := gen z
    let V := L.obj.nonvanishingLocus e
    let i : V ⟶ U := homOfLE (L.obj.nonvanishingLocus_le e)
    have base : V ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map i.op e) := by
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl le_rfl
    obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus base (L.obj.presheaf.map i.op s)
    have hmem : z ∈ ((pullback f).obj L.obj).nonvanishingLocus
        (f.pullbackSections L.obj V (L.obj.presheaf.map i.op s)) := by
      rw [← Scheme.Hom.pullbackSections_restrict, nonvanishingLocus_map]
      exact ⟨he, hz⟩
    rw [← hr, map_smulₛₗ, nonvanishingLocus_smul] at hmem
    have hb : z ∈ Z.basicOpen (f.app V r) := hmem.1
    rw [← Scheme.preimage_basicOpen, basicOpen_eq_inf_nonvanishingLocus i s base hr] at hb
    exact hb.2
  · let V := L.obj.nonvanishingLocus s
    let i : V ⟶ U := homOfLE (L.obj.nonvanishingLocus_le s)
    have base : V ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map i.op s) := by
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl le_rfl
    have h := Ample.generator f L.obj aff base
    rw [← Scheme.Hom.pullbackSections_restrict, nonvanishingLocus_map] at h
    exact h.trans inf_le_right

theorem cover (k : Type u) [Field k] [Infinite k] [X.Over (Spec (.of k))]
    [IsNoetherian Z] (dim : topologicalKrullDim Z = 1)
    (gen : ∀ z : Z, ∃ e : Γ(L.obj, U), f z ∈ L.obj.nonvanishingLocus e)
    (aff : ∀ s : Γ(L.obj, U), IsAffineOpen (L.obj.nonvanishingLocus s)) :
    let P := (InvertibleSheaf.pullback f).obj L
    ∃ a b : Γ(P.obj, ⊤), P.obj.nonvanishingLocus a ⊔ P.obj.nonvanishingLocus b = ⊤ ∧
      IsAffineOpen (P.obj.nonvanishingLocus a) ∧ IsAffineOpen (P.obj.nonvanishingLocus b) := by
  intro P
  have le : ⊤ ≤ f ⁻¹ᵁ U := by
    intro z _
    obtain ⟨s, hs⟩ := gen z
    exact L.obj.nonvanishingLocus_le s hs
  let t := f.pullbackSectionsLE L.obj U ⊤ le
  have eq (s : Γ(L.obj, U)) : P.obj.nonvanishingLocus (t s) =
      f ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    change ((pullback f).obj L.obj).nonvanishingLocus (t s) = _
    rw [show t = _ from rfl, Scheme.Hom.pullbackSectionsLE_apply, nonvanishingLocus_map,
      locus L f gen s (aff s), top_inf_eq]
  obtain ⟨a, b, cov⟩ := two L k f gen dim
  refine ⟨t a, t b, ?_⟩
  rw [eq, eq]
  exact ⟨cov, (aff a).preimage f, (aff b).preimage f⟩

end Pencil

end Surfaces.Eff
