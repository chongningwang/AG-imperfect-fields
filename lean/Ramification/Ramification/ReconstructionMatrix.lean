/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReconstructionJet

/-! # Explicit odd derivative matrix and full column rank -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Reconstruction

/-- Enumerate integer triples and retain the raw polynomials of weight q. -/
def raw (q : ℕ) : Finset ℕ[X] :=
  (univ.image fun t : Fin (q + 1) × Fin (q + 1) × Fin (q + 1) ↦
    C t.1.val + C t.2.1.val * X + C t.2.2.val * X ^ 2).filter fun G ↦
      G.eval 1 = q ∧ G.natDegree ≤ 2

theorem mem_raw {q : ℕ} {G : ℕ[X]} : G ∈ raw q ↔ G.eval 1 = q ∧ G.natDegree ≤ 2 := by
  rw [raw, mem_filter]
  refine and_iff_right_of_imp fun ⟨hg, hd⟩ ↦ ?_
  have := (quadratic_data hd).1
  exact mem_image.mpr ⟨(⟨G.coeff 0, by omega⟩, ⟨G.coeff 1, by omega⟩,
    ⟨G.coeff 2, by omega⟩), mem_univ _, (quadratic_form hd).symm⟩

/-- Oriented factors normalized at one. The degree bound in IsDeltaFactor
excludes quadratics in characteristic two. -/
def candidates (p q : ℕ) : Finset ℚ[X] := by
  classical
  exact ((raw q).image smithFactor).filter fun P ↦
    IsDeltaFactor p P ∧ ∀ i ≤ P.natDegree, 0 < P.coeff i

theorem mem_candidates {p q : ℕ} {P : ℚ[X]} : P ∈ candidates p q ↔
    IsDeltaFactor p P ∧ (∀ i ≤ P.natDegree, 0 < P.coeff i) ∧
    ∃ G : ℕ[X], G.eval 1 = q ∧ G.natDegree ≤ 2 ∧ smithFactor G = P := by
  classical
  simp only [candidates, mem_filter, mem_image, mem_raw, and_assoc]
  tauto

variable (U : Finset ℚ[X]) (q : ℕ)

/-- Row r starts at order three, so the last row has order 2L+1. -/
def matrix : Matrix (Fin (bound U)) U ℝ :=
  Matrix.of fun r P ↦ oddSequence (polynomialLoss q P.val) r.val

def data (f : ℝ → ℝ) (r : Fin (bound U)) : ℝ := oddSequence f r.val

theorem apply_matrix (x : ℚ[X] → ℝ) (r : Fin (bound U)) :
    (matrix U q).mulVec (fun P ↦ x P.val) r =
      ∑ P ∈ U, x P * oddSequence (polynomialLoss q P) r.val := by
  rw [Matrix.mulVec, dotProduct]
  simp only [matrix, Matrix.of_apply]
  rw [← sum_coe_sort U (fun P ↦ x P * oddSequence (polynomialLoss q P) r.val)]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem injective {p : ℕ} (h : ∀ P ∈ U, IsDeltaFactor p P) (hq : 0 < q) :
    Function.Injective (matrix U q).mulVec := by
  intro x y he
  let z (P : ℚ[X]) := if hp : P ∈ U then (x - y) ⟨P, hp⟩ else 0
  have hz : (matrix U q).mulVec (fun P ↦ z P.val) = 0 := by
    rw [show (fun P : U ↦ z P.val) = x - y by ext P; simp [z, P.property],
      Matrix.mulVec_sub, he, sub_self]
  have hk := kernel_zero q U z h hq (fun r hr ↦
    (apply_matrix U q z ⟨r, hr⟩).symm.trans (congrFun hz ⟨r, hr⟩))
  funext P
  simpa [z, P.property, sub_eq_zero] using hk P P.property

theorem full_column_rank (p : ℕ) (hq : 0 < q) :
    LinearIndependent ℝ (matrix (candidates p q) q).col :=
  Matrix.mulVec_injective_iff.mp
    (injective _ _ (fun _ h ↦ (mem_candidates.mp h).1) hq)

end Ramification.Reconstruction
