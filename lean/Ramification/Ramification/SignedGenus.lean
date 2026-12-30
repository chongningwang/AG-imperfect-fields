/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SeparableResidue

/-! # Genus recovery with a signed conductor residue -/

@[expose] public section
noncomputable section

namespace Ramification

variable {p e q D D' C C' : ℕ} {R : ℤ}

/-- The congruence only needs the first conductor identity. -/
theorem signed_genus_modEq (hq : 0 < q) (hd : p - 1 ∣ q - 1) (ht : p - 1 ∣ 2 * D)
    (hc : R = (q : ℤ) * C - 2 * D) :
    ((2 * D / (p - 1) : ℕ) : ℤ) ≡ ((q - 1) / (p - 1) : ℕ) * R [ZMOD q] := by
  let a := 2 * D / (p - 1)
  let b := (q - 1) / (p - 1)
  have ha : ((p - 1 : ℕ) : ℤ) * a = 2 * D := by exact_mod_cast Nat.mul_div_cancel' ht
  have hb : ((p - 1 : ℕ) : ℤ) * b + 1 = q := by
    exact_mod_cast (Nat.mul_div_cancel' hd ▸ Nat.sub_add_cancel hq : (p - 1) * b + 1 = q)
  rw [Int.modEq_iff_dvd]
  refine ⟨(b : ℤ) * C - a, ?_⟩
  change (b : ℤ) * R - a = _
  rw [hc, ← ha]
  linear_combination (a : ℤ) * hb.symm

theorem signed_genus_recovery (hp : p.Prime) (he : 0 < e)
    (ht : p - 1 ∣ 2 * D) (ht' : p - 1 ∣ 2 * D')
    (hc : R = (p ^ e : ℕ) * (C : ℤ) - 2 * D)
    (hc' : R = (p ^ e : ℕ) * (C' : ℤ) - 2 * D') :
    D ≡ D' [MOD p ^ e * (p - 1) / 2] := by
  have H := Int.natCast_modEq_iff.mp
    ((signed_genus_modEq (pow_pos hp.pos e) (Nat.sub_one_dvd_pow_sub_one p e) ht hc).trans
      (signed_genus_modEq (pow_pos hp.pos e) (Nat.sub_one_dvd_pow_sub_one p e) ht' hc').symm)
  have h := H.mul_left' (p - 1)
  rw [Nat.mul_div_cancel' ht, Nat.mul_div_cancel' ht', mul_comm (p - 1)] at h
  apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
  rw [Nat.mul_div_cancel' (even_modulus hp he)]
  exact h

theorem signed_genus_of_odd {f g : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    (hg : ∀ t, AnalyticAt ℝ g t) (h : SameHigherOdd f g)
    (hp : p.Prime) (he : 0 < e) (ht : p - 1 ∣ 2 * D) (ht' : p - 1 ∣ 2 * D')
    (hr : HasResidue f (((p ^ e : ℕ) : ℝ) * C - 2 * D))
    (hr' : HasResidue g (((p ^ e : ℕ) : ℝ) * C' - 2 * D')) :
    D ≡ D' [MOD p ^ e * (p - 1) / 2] := by
  refine signed_genus_recovery (C := C) (C' := C') hp he ht ht' rfl ?_
  exact_mod_cast h.residue_eq hf hg hr hr'

theorem small_prime_divisibility (hp : p.Prime) (hs : p ≤ 3) (D : ℕ) :
    p - 1 ∣ 2 * D := by
  have := hp.two_le
  interval_cases p <;> simp

theorem small_prime_genus_of_odd {f g : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    (hg : ∀ t, AnalyticAt ℝ g t) (h : SameHigherOdd f g)
    (hp : p.Prime) (he : 0 < e) (hs : p ≤ 3)
    (hr : HasResidue f (((p ^ e : ℕ) : ℝ) * C - 2 * D))
    (hr' : HasResidue g (((p ^ e : ℕ) : ℝ) * C' - 2 * D')) :
    D ≡ D' [MOD p ^ e * (p - 1) / 2] :=
  signed_genus_of_odd hf hg h hp he (small_prime_divisibility hp hs _)
    (small_prime_divisibility hp hs _) hr hr'

end Ramification
