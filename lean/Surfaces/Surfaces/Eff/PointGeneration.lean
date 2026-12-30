/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberLifting
public import Surfaces.Eff.SurfaceDualizing

/-! # Generation of the dualizing comparison from the exceptional layers -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

/-- The comparison is built from the trace isomorphism. The three remaining
local inputs concern the restriction of the upstairs sheaf, its layers, and
one positive order of vanishing on the inverse image of an affine open. -/
theorem RationalModel.point_dualizing_comparison
    (h : RationalModel (Y ↘ Spec (.of k))) (y : Y) (cl : IsClosed {y})
    (U : Y.affineOpens) (hy : y ∈ U.val)
    (M : Y.Modules) [M.IsFinitePresentation] (can : DualizingAt k Y 2 M) :
    let I := (Y.fromSpecResidueField y).ker
    let f := I.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let i := ((I.comap f).comap V.ι).subschemeι ≫ V.ι
    let _ : I.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    ∃ (N : I.blowup.Modules) (_ : N.IsFinitePresentation) (_ : DualizingAt k I.blowup 2 N)
      (a : (pullback f).obj M ⟶ N),
      IsIso ((pullbackPushforwardAdjunction f).homEquiv M N a) ∧
      IsIso ((restrictFunctor (f ⁻¹ᵁ f.isoLocus).ι).map a) ∧
      (GeneratedBySections ((pullback i).obj N) →
        (∀ n, Subsingleton (Cohomology ((pullback i).obj (vanishingOrder i N n)) 1)) →
        (∃ d : ℕ, 1 ≤ d ∧ Subsingleton (Cohomology ((vanishingOrder i N d).restrict V.ι) 1)) →
        Subsingleton (Cohomology (N.restrict V.ι) 1) ∧ Epi a) := by
  intro I f V i over
  obtain ⟨m, z⟩ := h.point y cl
  have := h.integral
  have := h.normal
  have := h.proper
  have := z.integral
  have := z.normal
  have : IsProper (I.blowup ↘ Spec (.of k)) := z.proper
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have := isNoetherian_of_finiteType (I.blowup ↘ Spec (.of k))
  obtain ⟨N, fp, dual⟩ := CanonicalExistence.surface_dualizing (k := k) z.ample z.dim
  obtain ⟨e⟩ := rational_dualizing_iso f z.ample h.dim h.rational can dual
  let adj := pullbackPushforwardAdjunction f
  refine ⟨N, fp, dual, (adj.homEquiv M N).symm e.hom, ?_, ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
    infer_instance
  · rw [Adjunction.homEquiv_counit, Functor.map_comp]
    have := ResolutionApproximation.counit f N
    infer_instance
  intro gen layers high
  have closed : IsClosedImmersion i := by
    apply restricted_closed
    have eq : (I.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
      (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
    rw [Scheme.IdealSheafData.support_comap]
    intro x hx
    have e : f x = y := Set.mem_singleton_iff.mp
      (eq ▸ (show f x ∈ (I.support : Set Y) from hx) : f x ∈ ({y} : Set Y))
    exact show f x ∈ U.val from e.symm ▸ hy
  have le : ⊤ ≤ i ⁻¹ᵁ V := by
    unfold i
    rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
    simp
  obtain ⟨van, lift⟩ := exceptional_descent i V le N layers high
  have : ((pushforward f).obj N).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso e ‹M.IsFinitePresentation›
  have := counit_epi_of_exceptional f i (point_exceptional_cover y cl U.val hy)
    U.val le N gen lift
  refine ⟨van, ?_⟩
  rw [Adjunction.homEquiv_counit]
  infer_instance

end Surfaces.Eff
