/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchConditions

/-! # Recovery with multiplicities and unknown inseparable degree -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification

open Polynomial

def HasBranchData (p e : ℕ) (f a : ℝ → ℝ) (D : Multiset ℕ) : Prop :=
  ∃ S, GeometricFactors p e f a S ∧ deltaValues (p ^ e) S = D.map (Nat.cast : ℕ → ℚ)

namespace HasBranchData

variable {p e d : ℕ} {f g a b : ℝ → ℝ} {D E : Multiset ℕ}

theorem recover (h : HasBranchData p e f a D) (k : HasBranchData p d g b E)
    (hp : 1 < p) (obs : SameHigherOdd f g) :
    a = b ∧ D = E ∧ (D ≠ 0 → e = d) := by
  obtain ⟨S, hs, hv⟩ := h
  obtain ⟨T, ht, hw⟩ := k
  obtain ⟨hab, hde, hd⟩ := hs.recover ht hp obs
  rw [hv, hw] at hde
  refine ⟨hab, Multiset.map_injective Nat.cast_injective hde, fun hn ↦ hd ?_⟩
  rintro rfl
  simp [deltaValues, hn] at hv

theorem bivariate (h : HasBranchData p e f a D) (k : HasBranchData p d f b E)
    (hp : 1 < p) {s r : ℝ → ℝ} (hs : f = s + a) (hr : f = r + b) :
    ∀ t u, s t + a u = r t + b u := by
  obtain ⟨rfl, _⟩ := h.recover k hp (fun _ _ ↦ rfl)
  rw [hs] at hr
  rw [add_right_cancel hr]
  exact fun _ _ ↦ rfl

end HasBranchData

end Ramification

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : V ⟶ Y) [IsFinite f] [IsDominant f] [f.IsOver (Spec (.of k))] (hs : Curves.Cover.Separable f)
  {p e : ℕ} (hprime : p.Prime) (he : 0 < e) (heq : q = p ^ e)
  (H : BranchConditions k ν q hi p)

include hprime he heq H in
theorem tensor_branchData :
    HasBranchData p e (tensorLoss k f hs ν q hi hq hp)
      (normalizationLoss ν q k hi hq hp) (branchDeltas k ν hi) := by
  refine ⟨_, tensor_geometric k ν q hi hq hp f hs heq
    (branchFactors_good k ν q hi hq hp hprime he heq H) (branchFactors_prod k ν q hi hq hp), ?_⟩
  rw [← heq]
  exact branchFactors_values k ν q hi hq hp hprime he heq H

omit [IsRegular V] in
theorem branchDeltas_zero :
    branchDeltas k ν hi = 0 ↔ ∀ x : closedPoints V, completedDelta ν k x.val = 0 := by
  constructor
  · intro hz x
    by_contra hn
    have := Curves.finite_residueField k x
    have hm : branchDelta k ν x ∈ branchDeltas k ν hi := (mem_copies _ _ _ _).mpr
      ⟨x, (branch_mem_support k ν hi x).mpr hn, finrank_pos.ne', rfl⟩
    simp [hz] at hm
  · intro h
    have he : (completedDelta_finite_support ν k hi).toFinset = ∅ := by
      ext x
      simp [h]
    simp [branchDeltas, copies, he]

include hprime he heq H in
theorem tensor_branch_recover {d : ℕ} {g b : ℝ → ℝ} {E : Multiset ℕ}
    (hg : HasBranchData p d g b E) (obs : SameHigherOdd (tensorLoss k f hs ν q hi hq hp) g) :
    normalizationLoss ν q k hi hq hp = b ∧ branchDeltas k ν hi = E ∧
      (branchDeltas k ν hi ≠ 0 → q = p ^ d) := by
  obtain ⟨ha, hv, hd⟩ := (tensor_branchData k ν q hi hq hp f hs hprime he heq H).recover
    hg hprime.one_lt obs
  exact ⟨ha, hv, fun hn ↦ heq.trans (congrArg (p ^ ·) (hd hn))⟩

end Ramification.Curve
