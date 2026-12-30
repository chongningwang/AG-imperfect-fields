/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.DeltaIso
public import Curves.ConstantEuler
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite

/-! # The multiset of local delta invariants of a finite modification -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Modification

variable {V W : Scheme.{u}} (f : V ⟶ W) (k : Type u) [Field k]
  [IsFinite f] [IsModification f] [W.Over (Spec (.of k))] [W.IsCurveOver k]

def deltas : Multiset ℕ :=
  (delta_finite_support f k).toFinset.val.map (fun x ↦ delta f k x.val)

theorem mem_deltas (n : ℕ) :
    n ∈ deltas f k ↔ ∃ x : closedPoints W, delta f k x.val = n ∧ n ≠ 0 := by
  rw [deltas, Multiset.mem_map]
  simp only [Finset.mem_val, Set.Finite.mem_toFinset, Function.mem_support]
  exact exists_congr fun x ↦ by grind

theorem deltas_pos (n : ℕ) (hn : n ∈ deltas f k) : 0 < n := by
  obtain ⟨_, _, h⟩ := (mem_deltas f k n).mp hn
  exact Nat.pos_of_ne_zero h

variable [V.Over (Spec (.of k))] [f.IsOver (Spec (.of k))] [IsIntegral V]

theorem deltas_sum :
    ((deltas f k).sum : ℤ) =
      eulerCharBelow k V (𝟙_ V.Modules) 2 - eulerCharBelow k W (𝟙_ W.Modules) 2 := by
  rw [euler_sub_eq_sum_delta f k]
  change ((∑ x ∈ (delta_finite_support f k).toFinset, delta f k x.val : ℕ) : ℤ) = _
  rw [Nat.cast_sum]
  symm
  apply finsum_eq_sum_of_support_subset
  intro x hx
  exact (delta_finite_support f k).mem_toFinset.mpr fun hz ↦ hx (by simp [hz])

theorem deltas_zero_iff_isIso : deltas f k = 0 ↔ IsIso f := by
  rw [← euler_eq_iff_isIso f k,
    ← sub_eq_zero (a := (eulerCharBelow k V (𝟙_ V.Modules) 2)), ← deltas_sum f k, Nat.cast_eq_zero]
  constructor
  · intro h
    rw [h, Multiset.sum_zero]
  · intro h
    by_contra hn
    obtain ⟨n, hn⟩ := Multiset.exists_mem_of_ne_zero hn
    exact (deltas_pos f k n hn).not_ge (by
      rw [← h]
      exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) n hn)

theorem deltas_zero_iff_regular [IsRegular V] : deltas f k = 0 ↔ IsRegular W :=
  (deltas_zero_iff_isIso f k).trans (isIso_iff_regular f)

end Curves.Modification
