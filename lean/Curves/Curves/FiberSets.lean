/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.FiberCount

/-! # Finite sets of points above a closed point -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k] [(base k K X).IsCurveOver K]

theorem finite_fiber (z : closedPoints X) :
    {y : closedPoints (base k K X) | projection k K X y.val = z.val}.Finite := by
  have := finite_residueField k z
  exact Finite.of_equiv _ (fiberEquiv k K X z.val)

def pointsAbove (z : closedPoints X) : Finset (closedPoints (base k K X)) :=
  (finite_fiber k K X z).toFinset

theorem mem_pointsAbove (z : closedPoints X) (y : closedPoints (base k K X)) :
    y ∈ pointsAbove k K X z ↔ projection k K X y.val = z.val :=
  Set.Finite.mem_toFinset _

theorem pointsAbove_card (z : closedPoints X) [Algebra.IsSeparable k (X.residueField z.val)] :
    (pointsAbove k K X z).card = Module.finrank k (X.residueField z.val) :=
  (Nat.card_eq_card_finite_toFinset (finite_fiber k K X z)).symm.trans
    (fiber_card_separable k K X z)

theorem pointsAbove_disjoint {ι : Type*} (j : closedPoints (base k K X) ↪ ι)
    (s : Set (closedPoints X)) : Set.PairwiseDisjoint s (fun z ↦ (pointsAbove k K X z).map j) := by
  intro a _ b _ hn
  apply Finset.disjoint_left.mpr
  intro y ha hb
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v, hv, he⟩ := Finset.mem_map.mp hb
  obtain rfl := j.injective he
  exact hn (Subtype.ext (((mem_pointsAbove k K X a v).mp hu).symm.trans
    ((mem_pointsAbove k K X b v).mp hv)))

end Curves.ConstantExtension
