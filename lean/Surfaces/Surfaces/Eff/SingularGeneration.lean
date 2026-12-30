/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PointGeneration
public import Surfaces.Eff.GenerationDescent

/-! # The finite-cut criterion for generation at a singular point -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

/-- R7f reduction. The dualizing sheaves, comparison, exact constants and degree
bound are constructed here. The hypotheses following the degree bound are the
remaining curve and relative vanishing inputs. -/
theorem RationalModel.singular_point_reduction
    (h : RationalModel (Y ↘ Spec (.of k))) (y : Y) (cl : IsClosed {y})
    (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y)) (U : Y.affineOpens) (hy : y ∈ U.val)
    (M : Y.Modules) [M.IsFinitePresentation] (can : DualizingAt k Y 2 M) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let E := B.subscheme
    let i := B.subschemeι ≫ V.ι
    let b : B.IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase.comap V.ι
    let L := (InvertibleSheaf.pullback B.subschemeι).obj b.toInvertibleSheaf
    let _ := point_maximal y cl U hy
    let _ := Ideal.Quotient.field (J.ideal U)
    let K := Γ(Y, U.val) ⧸ J.ideal U
    let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    ∃ (_ : E.Over (Spec (.of K))) (W : E.Modules) (_ : W.IsFinitePresentation)
      (_ : DualizingAt K E 1 W) (N : J.blowup.Modules) (_ : N.IsFinitePresentation)
      (_ : DualizingAt k J.blowup 2 N) (a : (pullback f).obj M ⟶ N),
      IsIso ((pullbackPushforwardAdjunction f).homEquiv M N a) ∧
      IsIso ((restrictFunctor (f ⁻¹ᵁ f.isoLocus).ι).map a) ∧
      Function.Bijective (baseRingToGlobalSections K E) ∧
      2 ≤ InvertibleSheaf.eulerDegree K L ∧
      (Module.finrank K (Cohomology W 1) = 1 →
        HasGeometricCuts K ((pullback i).obj N) (InvertibleSheaf.eulerDegree K L) →
        (∀ n, let F := (pullback i).obj (vanishingOrder i N n)
          ∃ (D : Scheme.{u}) (j : D ⟶ E), IsAffine D ∧ IsClosedImmersion j ∧
            Nonempty (AdjointCut W F j) ∧ (pullbackPushforwardAdjunction j).unit.app F ≠ 0) →
        (∃ d : ℕ, 1 ≤ d ∧ Subsingleton (Cohomology ((vanishingOrder i N d).restrict V.ι) 1)) →
        Subsingleton (Cohomology (N.restrict V.ι) 1) ∧ Epi a) := by
  intro J f V B E i b L mx fieldI K over
  obtain ⟨es, proper, dim, ample, constants, bound, unit, W, fp, dual, _⟩ :=
    h.exceptional_duality y cl U hy
  obtain ⟨N, fn, up, a, adj, iso, finish⟩ := h.point_dualizing_comparison y cl U hy M can
  refine ⟨es, W, fp, dual, N, fn, up, a, adj, iso, constants, bound sing, ?_⟩
  intro one cuts layers high
  have := isNoetherian_of_finiteType (E ↘ Spec (.of K))
  have := (h.point y cl).2.proper
  have := isNoetherian_of_finiteType (f ≫ Y ↘ Spec (.of k))
  have closed : IsClosedImmersion i := by
    apply restricted_closed
    have eq : (J.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
      (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
    rw [Scheme.IdealSheafData.support_comap]
    intro x hx
    have e : f x = y := Set.mem_singleton_iff.mp
      (eq ▸ (show f x ∈ (J.support : Set Y) from hx) : f x ∈ ({y} : Set Y))
    exact show f x ∈ U.val from e.symm ▸ hy
  refine finish (cuts.generate (bound sing)) ?_ high
  intro n
  obtain ⟨D, j, aff, c, ⟨cut⟩, nz⟩ := layers n
  have := vanishingOrder_fp i N n
  exact cut.vanish dual one nz

end Surfaces.Eff
