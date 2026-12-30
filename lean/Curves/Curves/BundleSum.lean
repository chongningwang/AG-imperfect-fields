/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-! # Finite direct sums of bundles of prescribed ranks -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules FiniteLocallyFreeSheaf FixedRank

universe u

namespace Curves.BundleSum

variable {V : Scheme.{u}} {r : ℕ → ℕ} (E : ∀ i, FixedRank V (r i))

def partialSum : ℕ → FiniteLocallyFreeSheaf V
  | 0 => (FixedRank.free V 0).obj
  | n + 1 => partialSum n ⊞ (E n).obj

theorem partial_rank (n : ℕ) (v : V) :
    (partialSum E n).rank v = ∑ i ∈ Finset.range n, r i := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum, rank_biprod_apply, ih, rank_apply, Finset.sum_range_succ]

def total (n : ℕ) : FixedRank V (∑ i ∈ Finset.range n, r i) :=
  ⟨partialSum E n, (isConstantRank_iff _ _).mpr (partial_rank E n)⟩

variable (k : Type u) [Field k] [V.Over (Spec (.of k))] [V.IsCurveOver k]
  [∀ y : CodimensionOnePoint V, IsDiscreteValuationRing (V.presheaf.stalk (y : V))]

theorem degree (n : ℕ) : vectorBundleDegree k (total E n) =
    ∑ i ∈ Finset.range n, vectorBundleDegree k (E i) := by
  induction n with
  | zero =>
    simpa only [vectorBundleDegree_def, total, partialSum, Finset.sum_range_zero] using
      vectorBundleDegree_free k V 0
  | succ n ih =>
    conv_rhs => rw [Finset.sum_range_succ, ← ih, ← vectorBundleDegree_biprod_of_isCurveOver]
    simp only [vectorBundleDegree_def, total, partialSum, Finset.sum_range_succ]
    rw [biprod_obj]

theorem euler (n : ℕ) : eulerCharBelow k V (total E n).obj.obj 2 =
    ∑ i ∈ Finset.range n, eulerCharBelow k V (E i).obj.obj 2 := by
  have h := degree E k n
  simp only [vectorBundleDegree_def, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Nat.cast_sum] at h
  omega

end Curves.BundleSum
