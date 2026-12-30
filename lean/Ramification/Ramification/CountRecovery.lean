/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.JumpRecovery

/-! # Recovering the congruence counts from the weighted rank polynomial -/

@[expose] public section
noncomputable section

open Finset

namespace Ramification.Dedekind

open Polynomial

theorem sum_coeff_lt {m : ℕ} (a : Fin m → ℕ) (k : ℕ) :
    ∑ j ∈ range k, (∑ i, (X : ℕ[X]) ^ a i).coeff j =
      (univ.filter fun i ↦ a i < k).card := by
  simp only [finsetSum_coeff, coeff_X_pow]
  rw [sum_comm, card_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  simp

theorem sorted_lt {m : ℕ} (a : ℕ → ℕ)
    (h : Monotone fun i : Fin m ↦ a i.val) {j : ℕ} (hj : j < m) (k : ℕ) :
    a j < k ↔ j < ∑ l ∈ range k, (∑ i : Fin m, (X : ℕ[X]) ^ a i.val).coeff l := by
  rw [sum_coeff_lt]
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone h (j := ⟨j, hj⟩)).symm

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Fintype ι] {x : ι → R} {V : Submodule R (ι → R)} (f : Formula x V)

include f

theorem Formula.order_lt {j : ℕ} (hj : j < Fintype.card ι) (k : ℕ) :
    smithOrder x j < k ↔ j < ∑ l ∈ range k, (DVR.hilbertPolynomial V).coeff l := by
  obtain ⟨s⟩ := f.diagonal
  rw [DVR.hilbertPolynomial_smith s.smith, s.exponent_smith]
  exact sorted_lt _ f.sorted hj k

variable {S κ : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Fintype κ] {y : κ → S} {W : Submodule S (κ → S)} (g : Formula y W)
  (he : DVR.hilbertPolynomial V = DVR.hilbertPolynomial W)

include g he

theorem Formula.card_eq : Fintype.card ι = Fintype.card κ := by
  rw [← f.rank, ← g.rank, ← DVR.hilbertPolynomial_one, ← DVR.hilbertPolynomial_one, he]

theorem Formula.order_eq (j : ℕ) (hj : j < Fintype.card ι) :
    smithOrder x j = smithOrder y j := by
  have hk (k : ℕ) : smithOrder x j < k ↔ smithOrder y j < k := by
    rw [f.order_lt hj, g.order_lt (hj.trans_eq (f.card_eq g he)), he]
  exact le_antisymm (Nat.le_of_lt_succ ((hk _).mpr (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((hk _).mp (Nat.lt_succ_self _)))

theorem Formula.count_eq [Nonempty ι] [Nonempty κ] (r : ℕ) :
    count x (r + 1) = count y (r + 1) :=
  count_eq_of_orders f.ordering.some g.ordering.some (f.card_eq g he) (f.order_eq g he) r

end Ramification.Dedekind
