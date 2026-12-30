/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.DirectEuler
public import Curves.NormalizationMono

/-! # Normalization colengths and Euler characteristics -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves.NormalizedModule

attribute [local instance] cohomologyBaseModule

attribute [local instance] stalkModule

open Modification

variable (k : Type u) [Field k] {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k]
  [∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)] [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (f : V ⟶ W) [IsFinite f] [IsModification f]
  (N : W.Modules) [N.IsQuasicoherent] [N.IsFiniteType] (hi : Function.Injective f)

abbrev defect := (cokernel (normalize k f N) : W.Modules)

omit [W.Over (Spec (.of k))] [W.IsCurveOver k] in
theorem direct_coherent : (directBundle k f N).IsQuasicoherent ∧
    (directBundle k f N).IsFiniteType := by
  let E := (normalizedBundle k f N).obj
  have : (directBundle k f N).IsQuasicoherent := isQuasicoherent_pushforward E f
  exact ⟨this, isFiniteType_of_finite_sections _ (E.finite_sections_pushforward f)⟩

include hi

theorem defect_support : {y : W | Nontrivial ((defect k f N).presheaf.stalk y)}.Finite := by
  obtain ⟨hq, hf⟩ := direct_coherent k f N
  exact cokernel_support k _ (defect_generic_zero f N k hi)

theorem finite_defect (y : W) :
    Module.Finite k ((defect k f N).presheaf.stalk y) := by
  obtain ⟨hq, hf⟩ := direct_coherent k f N
  exact finite_stalk_of_finite_support _ k (defect_support k f N hi) y

omit hi in
def colength (x : V) : ℕ :=
  Module.finrank k ((defect k f N).presheaf.stalk (f x))

theorem colength_support :
    (Function.support fun x : closedPoints V ↦ colength k f N x.val).Finite := by
  refine ((defect_support k f N hi).preimage
    (hi.comp (Subtype.val_injective (p := fun x ↦ x ∈ closedPoints V))).injOn).subset ?_
  intro x hx
  by_contra h
  have : Subsingleton ((defect k f N).presheaf.stalk (f x.val)) :=
    not_nontrivial_iff_subsingleton.mp h
  exact hx (Module.finrank_zero_of_subsingleton)

theorem euler_normalize [f.IsOver (Spec (.of k))]
    (ht : ∀ y : W, Module.IsTorsionFree (W.presheaf.stalk y) (N.presheaf.stalk y)) :
    eulerCharBelow k V (normalizedBundle k f N).obj 2 - eulerCharBelow k W N 2 =
      ∑ᶠ x : closedPoints V, (colength k f N x.val : ℤ) := by
  have := normalize_mono f N k hi ht
  rw [direct_euler k f _ (normalize k f N) (defect_generic_zero f N k hi),
    ← finsum_comp_equiv (closedEquiv f hi)]
  rfl

end Curves.NormalizedModule
