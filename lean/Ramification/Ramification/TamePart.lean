/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CoverPolynomial
public import Ramification.TameIndices

/-! # Tame data for the maximal separable factor -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

/-- Record the indices using any tame model of the maximal separable factor. -/
def HasTameIndices (s : Multiset ℕ) : Prop :=
  (∃ hs : Separable f, IsTame k f hs ∧ separableIndices k f hs = s) ∨
  (¬ Separable f ∧
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ d : SeparableFactor k f,
      let _ := d.overK
      let _ := d.curve
      let _ := d.regular
      let _ := d.hOver
      let _ := d.hFinite
      let _ := d.hDominant
      IsTame k d.h d.separable ∧ separableIndices k d.h d.separable = s)

theorem tame_of_separable (hs : Separable f) (ht : IsTame k f hs) :
    HasTameIndices k f (separableIndices k f hs) :=
  .inl ⟨hs, ht, rfl⟩

theorem tame_of_factor (hs : ¬ Separable f) (d : SeparableFactor k f) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    IsTame k d.h d.separable → HasTameIndices k f (separableIndices k d.h d.separable) := by
  intro _ _ _ _ _ _ _ ht
  exact .inr ⟨hs, d, ht, rfl⟩

variable (p : ℕ) [CharP k p] {s : Multiset ℕ}

theorem tame_part (h : HasTameIndices k f s) :
    Tame.indices p s ∧
      ∀ x, atExp (Tame.polynomial s) x = Real.exp (-separablePart k f x) := by
  rcases h with ⟨hs, ht, rfl⟩ | ⟨hs, d, ht, rfl⟩
  · rw [separablePart, dite_eq_left hs]
    exact ⟨indices_tame k f hs ht p, separableIndices_loss k f hs ht⟩
  · let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    have := d.curve
    have := d.regular
    have := d.hOver
    have := d.hFinite
    have := d.hDominant
    rw [separablePart_eq k f hs d]
    exact ⟨indices_tame k d.h d.separable ht p, separableIndices_loss k d.h d.separable ht⟩

variable [Fact p.Prime]

theorem presentation_of_tame (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))
    (h : HasTameIndices k f s) :
    Tame.Presentation p (coverLoss k f hgeo) (separablePart k f)
      (normalizationPart k f hgeo) s := by
  obtain ⟨hi, ht⟩ := tame_part k f p h
  exact tame_presentation k f hgeo p hi ht

include p in
theorem tame_indices_unique {t : Multiset ℕ} (h : HasTameIndices k f s)
    (j : HasTameIndices k f t) : s = t := by
  have aux {u : Multiset ℕ} (hu : HasTameIndices k f u) :
      Tame.Presentation p (separablePart k f) (separablePart k f) 0 u := by
    obtain ⟨hi, ht⟩ := tame_part k f p hu
    exact ⟨hi, (add_zero _).symm, ht, 0, 1, by simp [LinearPolynomial, atExp]⟩
  exact Tame.recover_indices (Fact.out : p.Prime).one_lt (aux h) (aux j)

end Ramification.Curve
