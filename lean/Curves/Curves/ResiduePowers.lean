/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.CompletedDelta
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Separable residue fields and Frobenius powers -/

@[expose] public section
noncomputable section

open Module IsLocalRing

namespace Curves

variable {k L B : Type*} [Field k] [Field L] [Algebra k L]
  [CommRing B] [IsLocalRing B] [Algebra k B]

theorem span_powers (p e : ℕ) [ExpChar k p] [Algebra.IsSeparable k L]
    (U : Submodule k L) (h : ∀ x : L, x ^ p ^ e ∈ U) : U = ⊤ := by
  apply top_unique
  rw [← Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p e
    (Module.Free.chooseBasis k L).span_eq]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ h _)

theorem residue_range_of_powers (p e : ℕ) [ExpChar k p]
    [Algebra.IsSeparable k (ResidueField B)] (A : Subalgebra k B)
    (h : ∀ x : B, x ^ p ^ e ∈ A) :
    A.map (IsScalarTower.toAlgHom k B (ResidueField B)) = ⊤ := by
  apply top_unique
  have ht := span_powers p e (A.map (IsScalarTower.toAlgHom k B (ResidueField B))).toSubmodule
  suffices (A.map (IsScalarTower.toAlgHom k B (ResidueField B))).toSubmodule = ⊤ from
    fun x _ ↦ show x ∈ (A.map _).toSubmodule by rw [this]; trivial
  apply ht
  intro x
  obtain ⟨b, rfl⟩ := residue_surjective x
  exact ⟨_, h b, map_pow (residue B) b _⟩

theorem residue_lift_of_powers (p e : ℕ) [ExpChar k p]
    [Algebra.IsSeparable k (ResidueField B)] (A : Subalgebra k B)
    (h : ∀ x : B, x ^ p ^ e ∈ A) (b : B) :
    ∃ a : A, residue B (a : B) = residue B b := by
  have hm : residue B b ∈ A.map (IsScalarTower.toAlgHom k B (ResidueField B)) := by
    rw [residue_range_of_powers p e A h]
    trivial
  obtain ⟨a, ha, he⟩ := hm
  exact ⟨⟨a, ha⟩, he⟩

theorem separable_completed_residue (k B : Type*) [Field k] [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [Algebra k B] [Algebra.IsSeparable k (ResidueField B)] :
    Algebra.IsSeparable k (ResidueField (AdicCompletion (maximalIdeal B) B)) :=
  Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl k)
    (Modification.residueEquiv k B).toRingEquiv (by ext; simp)

end Curves
