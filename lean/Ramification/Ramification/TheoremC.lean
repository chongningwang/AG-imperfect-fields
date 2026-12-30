/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GeneralLoss

/-! # Theorem C for the Euler-corrected filtration loss -/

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

def generalBivariate (x y : ℝ) : ℝ := separablePart k f x + inseparableLoss k f p y

theorem generalBivariate_diagonal (x : ℝ) :
    generalBivariate k f p x x = generalLoss k f p x := rfl

theorem generalLoss_separable (hs : Separable f) :
    generalLoss k f p = separableLoss k f hs := by
  rw [generalLoss, inseparableLoss_separable k f p hs, add_zero, separablePart, dite_eq_left hs]

theorem general_presentation (ht : HasTameIndices k f s) :
    Tame.Presentation p (generalLoss k f p) (separablePart k f) (inseparableLoss k f p) s :=
  presentation_with_linear k f p ht (inseparableLoss_polynomial k f p)

variable (l : Type v) [Field l] [CharP l p] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (g : U ⟶ V) [IsDominant g] [IsFinite g] [g.IsOver (Spec (.of l))]
  {t : Multiset ℕ} (ht : HasTameIndices k f s) (jt : HasTameIndices l g t)

include ht jt

/-- Theorem C. Both losses and the residue-weighted indices are determined by
the diagonal loss, with neither degree given. -/
theorem theoremC (he : generalLoss k f p = generalLoss l g p) :
    separablePart k f = separablePart l g ∧
      inseparableLoss k f p = inseparableLoss l g p ∧ s = t :=
  tame_compare k f p l g ht jt (inseparableLoss_polynomial k f p)
    (inseparableLoss_polynomial l g p) he

theorem theoremC_bivariate (he : generalLoss k f p = generalLoss l g p) :
    generalBivariate k f p = generalBivariate l g p := by
  obtain ⟨h, j, _⟩ := theoremC k f p l g ht jt he
  funext x y
  rw [generalBivariate, generalBivariate, h, j]

end Ramification.Curve
