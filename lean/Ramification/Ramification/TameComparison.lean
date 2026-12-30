/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TamePart

/-! # Recovery for tame covers from polynomial inseparable losses -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u v

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable (p : ℕ) [Fact p.Prime] [CharP k p] {s : Multiset ℕ}

open Polynomial

/-- The allowed linear term also covers a nonreduced twist. -/
def HasInseparablePolynomial (r : ℕ) (N : ℝ → ℝ) : Prop :=
  ∃ (a : ℝ) (P : ℚ[X]), LinearPolynomial N a (expand ℚ r P)

omit [Fact p.Prime] in
theorem presentation_with_linear (ht : HasTameIndices k f s) {N : ℝ → ℝ}
    (hn : HasInseparablePolynomial p N) :
    Tame.Presentation p (separablePart k f + N) (separablePart k f) N s := by
  obtain ⟨hi, hh⟩ := tame_part k f p ht
  exact ⟨hi, rfl, hh, hn⟩

variable (l : Type v) [Field l] [CharP l p] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (g : U ⟶ V) [IsDominant g] [IsFinite g] [g.IsOver (Spec (.of l))]
  {t : Multiset ℕ} (ht : HasTameIndices k f s) (jt : HasTameIndices l g t)

include ht jt

theorem tame_compare {N M : ℝ → ℝ}
    (hn : HasInseparablePolynomial p N) (hm : HasInseparablePolynomial p M)
    (he : separablePart k f + N = separablePart l g + M) :
    separablePart k f = separablePart l g ∧ N = M ∧ s = t := by
  have h := presentation_with_linear k f p ht hn
  rw [he] at h
  exact Tame.recover (Fact.out : p.Prime).one_lt h (presentation_with_linear l g p jt hm)

variable (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))
  (jgeo : ¬ Separable g → GeometricallyIntegral (U ↘ Spec (.of l)))
  (he : coverLoss k f hgeo = coverLoss l g jgeo)

include he p

/-- Theorem C for the covers of Theorem A, including all separable covers. -/
theorem theoremC_of_geometric :
    separablePart k f = separablePart l g ∧
    normalizationPart k f hgeo = normalizationPart l g jgeo ∧ s = t := by
  have h := presentation_of_tame k f p hgeo ht
  rw [he] at h
  exact Tame.recover (Fact.out : p.Prime).one_lt h (presentation_of_tame l g p jgeo jt)

theorem tame_bivariate :
    bivariateLoss k f hgeo = bivariateLoss l g jgeo := by
  obtain ⟨h, j, _⟩ := theoremC_of_geometric k f p l g ht jt hgeo jgeo he
  funext x y
  rw [bivariateLoss, bivariateLoss, h, j]

theorem tame_counts (m : ℕ) : s.count m = t.count m := by
  rw [(theoremC_of_geometric k f p l g ht jt hgeo jgeo he).2.2]

end Ramification.Curve
