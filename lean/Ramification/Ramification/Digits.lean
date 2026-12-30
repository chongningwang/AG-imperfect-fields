/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Diagonal

/-! # Counting residue matches and factoring the jump polynomial (Lemma 2.5) -/

@[expose] public section
noncomputable section

open Finset Polynomial

namespace Ramification.Dedekind

private theorem blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (b d : ℕ) :
    ∑ j ∈ range (b * d), f j = ∑ q ∈ range b, ∑ r ∈ range d, f (r + d * q) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (finProdFinEquiv (m := b) (n := d)),
    Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun q ↦ ∑ r ∈ range d, f (r + d * q))]
  apply sum_congr rfl
  intro q _
  exact Fin.sum_univ_eq_sum_range (fun r ↦ f (r + d * q.val)) d

/-- Number of matches among indices strictly before j. -/
def matchCount (d i j : ℕ) := ∑ k ∈ range j, if i % d = k % d then 1 else 0

private theorem matchCount_blocks {d : ℕ} (hd : 0 < d) (i j : ℕ) :
    matchCount d i j = j / d + ∑ r ∈ range (j % d), if i % d = r then 1 else 0 := by
  have hb (q : ℕ) (r : ℕ) (hr : r < d) : (r + d * q) % d = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  unfold matchCount
  conv_lhs => arg 1; arg 1; rw [← Nat.div_add_mod j d, mul_comm]
  rw [sum_range_add, blocks]
  congr 1
  · convert (sum_const (s := range (j / d)) (b := (1 : ℕ))) using 1
    · apply sum_congr rfl
      intro q _
      convert sum_ite_eq_of_mem (range d) (i % d) (fun _ ↦ 1) (mem_range.mpr (Nat.mod_lt i hd))
        using 1
      apply sum_congr rfl
      intro r hr
      rw [hb _ _ (mem_range.mp hr)]
    · simp
  · apply sum_congr rfl
    intro r hr
    rw [add_comm, mul_comm, hb _ _ ((mem_range.mp hr).trans (Nat.mod_lt j hd))]

theorem matchCount_le {d : ℕ} (hd : 0 < d) (i j : ℕ) : j / d ≤ matchCount d i j := by
  rw [matchCount_blocks hd]
  exact Nat.le_add_right _ _

theorem matchCount_self {d : ℕ} (hd : 0 < d) (j : ℕ) : matchCount d j j = j / d := by
  rw [matchCount_blocks hd, sum_eq_zero, add_zero]
  exact fun _ hr ↦ ite_eq_right (mem_range.mp hr).ne'

/-- The level-zero count is 1. Levels after N contribute zero for every j < m. -/
def jump (c : ℕ → ℕ) (N j : ℕ) : ℕ := ∑ r ∈ range N, j / c (r + 1)

theorem jump_mono (c : ℕ → ℕ) (N : ℕ) : Monotone (jump c N) :=
  fun _ _ h ↦ sum_le_sum fun _ _ ↦ Nat.div_le_div_right h

variable {c : ℕ → ℕ} {N : ℕ}

private theorem block_jump {d e : ℕ} (hde : d ∣ e) (hlt' : d < e)
    (hc : ∀ r < N, c (r + 1) ∣ d ∨ e ≤ c (r + 1))
    {i b : ℕ} (hi : i < d) (hb : b < e / d) :
    jump c N (i + d * b) = jump c N i + b * jump c N d := by
  unfold jump
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rcases hc r (mem_range.mp hr) with h | h
  · rw [add_comm, mul_comm d, Nat.add_div_of_dvd_right (dvd_mul_of_dvd_right h _),
      Nat.mul_div_assoc b h, add_comm]
  · have hlt : i + d * b < e := by
      calc
        _ < d * (b + 1) := by rw [mul_add, mul_one, add_comm]; omega
        _ ≤ d * (e / d) := Nat.mul_le_mul_left _ hb
        _ = e := Nat.mul_div_cancel' hde
    rw [Nat.div_eq_of_lt (hlt.trans_le h), Nat.div_eq_of_lt ((hi.trans hlt').trans_le h),
      Nat.div_eq_of_lt (hlt'.trans_le h), mul_zero, add_zero]

/-- A chain may contain repetitions. These contribute a factor of one. -/
theorem factorization (d : ℕ → ℕ) (h : ℕ) (h₀ : d 0 = 1)
    (hp : ∀ i ≤ h, 0 < d i) (hd : ∀ i < h, d i ∣ d (i + 1))
    (hc : ∀ i < h, ∀ r < N, c (r + 1) ∣ d i ∨ d (i + 1) ≤ c (r + 1)) :
    (∑ j ∈ range (d h), (X : ℕ[X]) ^ jump c N j) =
      ∏ i ∈ range h, ∑ b ∈ range (d (i + 1) / d i), X ^ (b * jump c N (d i)) := by
  induction h with
  | zero => simp [h₀, jump]
  | succ h ih =>
    rw [prod_range_succ, ← ih (fun i hi ↦ hp i (by omega)) (fun i hi ↦ hd i (by omega))
      (fun i hi ↦ hc i (by omega))]
    conv_lhs => arg 1; arg 1; rw [← Nat.div_mul_cancel (hd h (by omega))]
    rw [blocks, mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    by_cases he : d h = d (h + 1)
    · rw [← he, Nat.div_self (hp h (by omega))] at hb
      have : b = 0 := by simp at hb; omega
      simp [this]
    rw [block_jump (hd h (by omega))
      (lt_of_le_of_ne (Nat.le_of_dvd (hp _ le_rfl) (hd h (by omega))) he) (hc h (by omega))
      (mem_range.mp hi) (mem_range.mp hb), pow_add]

/-- A zero of a product of nonempty geometric blocks is a root of unity. -/
theorem root_of_blocks {p : ℕ[X]} {h : ℕ} {b v : ℕ → ℕ} (hb : ∀ i < h, 0 < b i)
    (hp : p = ∏ i ∈ range h, ∑ j ∈ range (b i), X ^ (j * v i))
    {z : ℂ} (hz : (p.map (Nat.castRingHom ℂ)).IsRoot z) :
    ∃ k : ℕ, 0 < k ∧ z ^ k = 1 := by
  have he : aeval z p = 0 := by
    rw [IsRoot.def, eval_map] at hz
    exact hz
  rw [hp, map_prod, prod_eq_zero_iff] at he
  obtain ⟨i, hi, hi'⟩ := he
  have hbi := hb i (mem_range.mp hi)
  simp only [map_sum, map_pow, aeval_X, mul_comm _ (v i), pow_mul] at hi'
  have hv : 0 < v i := by
    by_contra! hle
    have h0 : v i = 0 := by omega
    simp [h0, hbi.ne'] at hi'
  refine ⟨v i * b i, Nat.mul_pos hv hbi, ?_⟩
  rw [pow_mul, ← sub_eq_zero, ← geom_sum_mul, hi', zero_mul]

end Ramification.Dedekind
