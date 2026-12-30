/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Formula

/-! # Recovering the congruence counts from Smith orders -/

@[expose] public section
noncomputable section

open Finset

namespace Ramification.Dedekind

variable {c d : ℕ → ℕ} {N r m : ℕ}

/-- At a first disagreement, evaluate the floor sum at the smaller count. -/
theorem jump_strict (hd : Monotone d) (hr : r < N) (hc : 0 < c (r + 1))
    (he : ∀ i < r, c (i + 1) = d (i + 1)) (hlt : c (r + 1) < d (r + 1)) :
    jump d N (c (r + 1)) < jump c N (c (r + 1)) := by
  apply sum_lt_sum
  · intro i _
    by_cases hi : i < r
    · rw [he i hi]
    rw [Nat.div_eq_of_lt (hlt.trans_le (hd (by omega : r + 1 ≤ i + 1)))]
    exact Nat.zero_le _
  · exact ⟨r, mem_range.mpr hr, by rw [Nat.div_eq_of_lt hlt, Nat.div_self hc]; decide⟩

theorem jump_injective (hc : Monotone c) (hd : Monotone d)
    (pc : ∀ i, 0 < c i) (pd : ∀ i, 0 < d i)
    (ec : ∀ i ≥ N, c i = m) (ed : ∀ i ≥ N, d i = m)
    (he : ∀ j < m, jump c N j = jump d N j) (r : ℕ) :
    c (r + 1) = d (r + 1) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : N ≤ r + 1
    · rw [ec _ h, ed _ h]
    rcases lt_trichotomy (c (r + 1)) (d (r + 1)) with hl | hl | hl
    · have hm := hl.trans_le ((hd (le_of_not_ge h)).trans_eq (ed N le_rfl))
      exact False.elim ((jump_strict hd (by omega) (pc _) ih hl).ne (he _ hm).symm)
    · exact hl
    · have hm := hl.trans_le ((hc (le_of_not_ge h)).trans_eq (ec N le_rfl))
      exact False.elim ((jump_strict hc (by omega) (pd _) (fun i hi ↦ (ih i hi).symm) hl).ne
        (he _ hm))

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Fintype ι] [Nonempty ι] {x : ι → R}

theorem Ordering.monotone (o : Ordering x) : Monotone (count x) :=
  fun i j hij ↦ Nat.le_of_dvd (count_pos x j) (o.dvd_of_le i j hij)

omit [Nonempty ι] in
theorem Ordering.jump_eq (o : Ordering x) (hn : o.N ≤ N) (j : ℕ) (hj : j < Fintype.card ι) :
    jump (count x) N j = smithOrder x j := by
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  rw [mem_coe, mem_range]
  by_contra! h
  exact hi (by dsimp; rw [o.stable (hn.trans (h.trans (Nat.le_succ _))), Nat.div_eq_of_lt hj])

theorem count_eq_of_orders {S κ : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Fintype κ] [Nonempty κ] {y : κ → S} (o : Ordering x) (p : Ordering y)
    (hm : Fintype.card ι = Fintype.card κ)
    (he : ∀ j < Fintype.card ι, smithOrder x j = smithOrder y j) (r : ℕ) :
    count x (r + 1) = count y (r + 1) := by
  let n := max o.N p.N
  have ho : o.N ≤ n := le_max_left _ _
  have hp : p.N ≤ n := le_max_right _ _
  exact jump_injective o.monotone p.monotone (count_pos x) (count_pos y)
    (fun _ h ↦ o.stable (ho.trans h)) (fun _ h ↦ (p.stable (hp.trans h)).trans hm.symm)
    (fun j hj ↦ by rw [o.jump_eq ho j hj, p.jump_eq hp j (hj.trans_eq hm), he j hj]) r

end Ramification.Dedekind
