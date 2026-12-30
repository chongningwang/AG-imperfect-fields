/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReconstructionMatrix

/-! # Solving the odd derivative system and reading off the delta multiset -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Reconstruction

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

theorem gram_unit {A : Matrix m n ℝ} (h : Function.Injective A.mulVec) :
    IsUnit (A.transpose * A).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have hz : (A.transpose * A).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, he, sub_self]
  have hd := congrArg (fun v ↦ dotProduct (x - y) v) hz
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_zero, dotProduct_self_eq_zero, Matrix.mulVec_sub, sub_eq_zero] at hd
  exact h hd

variable (U : Finset ℚ[X]) (q : ℕ)

/-- Solve the normal equations from the derivative vector alone. -/
def solve (b : Fin (bound U) → ℝ) : U → ℝ :=
  let A := matrix U q
  (A.transpose * A)⁻¹.mulVec (A.transpose.mulVec b)

theorem solve_apply (hi : Function.Injective (matrix U q).mulVec) (v : U → ℝ) :
    solve U q ((matrix U q).mulVec v) = v := by
  unfold solve
  dsimp only
  rw [Matrix.mulVec_mulVec v, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (gram_unit hi), Matrix.one_mulVec]

def counts (S : Multiset ℚ[X]) (P : U) : ℝ := S.count P.val

/-- For exact observations the coordinates are natural numbers. -/
def decode (b : Fin (bound U) → ℝ) : Multiset ℕ :=
  copies univ (fun P : U ↦ ⌊solve U q b P⌋₊)
    (fun P ↦ ⌊(q : ℚ) * P.val.derivative.eval 1⌋₊)

theorem sum_counts {M : Type*} [AddCommMonoid M] (g : ℚ[X] → M) (S : Multiset ℚ[X])
    (hs : ∀ P ∈ S, P ∈ U) :
    ∑ P ∈ U, S.count P • g P = (S.map g).sum := by
  rw [sum_multiset_map_count]
  symm
  exact sum_subset (fun P hp ↦ hs P (Multiset.mem_toFinset.mp hp)) fun P _ hp ↦ by
    rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hp), zero_smul]

theorem decode_apply (hi : Function.Injective (matrix U q).mulVec)
    (S : Multiset ℚ[X]) (hs : ∀ P ∈ S, P ∈ U) {D : Multiset ℕ}
    (hv : deltaValues q S = D.map (Nat.cast : ℕ → ℚ)) :
    decode U q ((matrix U q).mulVec (counts U S)) = D := by
  unfold decode copies
  simp only [solve_apply U q hi, counts, Nat.floor_natCast]
  let g := fun P : ℚ[X] ↦ ⌊(q : ℚ) * P.derivative.eval 1⌋₊
  have hh := sum_counts U (fun P ↦ ({g P} : Multiset ℕ)) S hs
  rw [← sum_coe_sort] at hh
  have hg : S.map g = D := by
    have hm : S.map g = (deltaValues q S).map (fun x ↦ ⌊x⌋₊) := by
      rw [deltaValues, Multiset.map_map]; rfl
    rw [hm, hv, Multiset.map_map]
    simp
  have hm := Multiset.sum_map_singleton (S.map g)
  rw [Multiset.map_map] at hm
  simpa only [Multiset.nsmul_singleton] using hh.trans (hm.trans hg)

end Ramification.Reconstruction
