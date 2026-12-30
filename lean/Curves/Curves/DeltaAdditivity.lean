/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.NormalizationComparison
public import Curves.ModificationBase
public import TauCeti.AlgebraicGeometry.Birational.Irreducible

/-! # Additivity of total delta along a chain of modifications -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Modification

variable {V W Z : Scheme.{u}} (f : V ⟶ W) (k : Type u) [Field k]
  [V.Over (Spec (.of k))] [W.Over (Spec (.of k))] [f.IsOver (Spec (.of k))]
  [IsFinite f] [IsModification f] [W.IsCurveOver k] [V.IsCurveOver k]

theorem deltas_comp (g : Z ⟶ V) [IsIntegral Z] [Z.Over (Spec (.of k))]
    [g.IsOver (Spec (.of k))] [IsFinite g] [IsModification g] :
    (deltas (g ≫ f) k).sum = (deltas g k).sum + (deltas f k).sum := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, deltas_sum, deltas_sum, deltas_sum]
  abel

theorem delta_decomposition :
    (normalizationDeltas k W).sum = (normalizationDeltas k V).sum + (deltas f k).sum := by
  let j := V.fromSpecStalk (genericPoint V)
  let _ : j.normalization.Over (Spec (.of k)) := ⟨j.fromNormalization ≫ V ↘ Spec (.of k)⟩
  have : j.fromNormalization.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (V ↘ Spec (.of k))
  rw [← deltas_sum_normalization (j.fromNormalization ≫ f) k, deltas_comp]
  rfl

theorem delta_le_normalization :
    (deltas f k).sum ≤ (normalizationDeltas k W).sum := by
  rw [delta_decomposition f k]
  exact Nat.le_add_left _ _

theorem delta_eq_iff_regular :
    (deltas f k).sum = (normalizationDeltas k W).sum ↔ IsRegular V := by
  rw [delta_decomposition f k, eq_comm, Nat.add_eq_right]
  have h : (normalizationDeltas k V).sum = 0 ↔ normalizationDeltas k V = 0 := by
    refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, Multiset.sum_zero]⟩
    by_contra hn
    obtain ⟨n, hn⟩ := Multiset.exists_mem_of_ne_zero hn
    exact (normalizationDeltas_pos k V n hn).not_ge (by
      rw [← hz]
      exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) n hn)
  exact h.trans (normalizationDeltas_zero k V)

end Curves.Modification

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {V W : Scheme.{u}} [V.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  (f : V ⟶ W) [f.IsOver (Spec (.of k))] [IsModification f]

include f in
theorem integral_source [IsIntegral (base k K W)] [IsReduced (base k K V)] :
    IsIntegral (base k K V) := by
  have := extendMap_modification k K f
  have := (IsModification.birational (extendMap k K f)).irreducibleSpace
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Curves.ConstantExtension
