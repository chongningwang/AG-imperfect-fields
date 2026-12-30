/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Residues

/-! # Valuations of the Newton interpolation columns -/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing IsLocalRing Finset

namespace Ramification.Dedekind

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

namespace Ordering

variable [Fintype ι] {x : ι → R} (o : Ordering x)
local notation "m" => Fintype.card ι

/-- Extend the ordered tuple by zero for convenience in range products. -/
def point (k : ℕ) : R := if h : k < m then x (o.label ⟨k, h⟩) else 0

/-- Evaluation of the monic Newton polynomial of degree j at all conjugates. -/
def column (j : ℕ) (i : ι) : R := ∏ k ∈ range j, (x i - o.point k)

def pivot (j : Fin m) := o.column j.val (o.label j)

theorem column_zero {i : Fin m} {j : ℕ} (h : i.val < j) : o.column j (o.label i) = 0 := by
  apply prod_eq_zero (mem_range.mpr h)
  simp [point, i.isLt]

private theorem value_prod (f : ℕ → R) (j : ℕ) :
    addVal R (∏ k ∈ range j, f k) = ∑ k ∈ range j, addVal R (f k) := by
  induction j with
  | zero => simp
  | succ j ih => rw [prod_range_succ, addVal_mul, ih, sum_range_succ]

private theorem diff_order (i l : Fin m) (hil : i ≠ l) :
    addVal R (x (o.label i) - x (o.label l)) =
      ↑(∑ r ∈ range o.N, if i.val % count x (r + 1) = l.val % count x (r + 1)
        then 1 else 0 : ℕ) := by
  let v := addVal R (x (o.label i) - x (o.label l))
  have hlt : v < o.N := lt_of_not_ge fun h ↦ hil
    (o.label.injective (o.sep _ le_rfl ((reduction_eq _ _ _ _).mpr h)))
  have hv := ENat.natCast_toNat (hlt.trans_le le_top).ne
  have hn : v.toNat < o.N := by exact_mod_cast (hv.trans_lt hlt)
  have hset : (range o.N).filter (fun r ↦
      i.val % count x (r + 1) = l.val % count x (r + 1)) = range v.toNat := by
    ext r
    rw [mem_filter, mem_range, mem_range]
    by_cases hr : r < o.N
    · rw [and_iff_right hr, ← o.congr _ hr, reduction_eq]
      change (↑(r + 1) : ℕ∞) ≤ v ↔ _
      rw [← hv, Nat.cast_le, ENat.toNat_natCast]
      omega
    · omega
  rw [← card_filter, hset, card_range]
  exact hv.symm

theorem column_order (i j : Fin m) (h : j ≤ i) :
    addVal R (o.column j.val (o.label i)) =
      ↑(∑ r ∈ range o.N, matchCount (count x (r + 1)) i.val j.val) := by
  unfold column matchCount
  rw [value_prod, sum_comm, Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := (mem_range.mp hk).trans j.isLt
  rw [point, dite_eq_left hk']
  exact o.diff_order i ⟨k, hk'⟩ (ne_of_gt (lt_of_lt_of_le (Fin.mk_lt_mk.mpr
    (mem_range.mp hk)) h))

theorem pivot_order [Nonempty ι] (j : Fin m) :
    addVal R (o.pivot j) = jump (count x) o.N j.val := by
  rw [pivot, column_order _ _ _ le_rfl]
  simp only [matchCount_self (count_pos _ _), jump]

theorem pivot_dvd [Nonempty ι] (i j : Fin m) :
    o.pivot j ∣ o.column j.val (o.label i) := by
  rcases lt_or_ge i j with h | h
  · rw [o.column_zero h]
    exact dvd_zero _
  rw [← addVal_le_iff_dvd, o.pivot_order, o.column_order i j h, Nat.cast_le]
  exact sum_le_sum fun _ _ ↦ matchCount_le (count_pos _ _) _ _

end Ordering
end Ramification.Dedekind
