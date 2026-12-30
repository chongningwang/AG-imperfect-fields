/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.OddRecovery

/-! # The arithmetic of Theorem B(1) -/

@[expose] public section
noncomputable section

namespace Ramification

variable {p e D D' R R' C C' : ℕ}

theorem genus_modEq_pow (hp : p.Prime) (ht : p - 1 ∣ 2 * D)
    (hc : R + 2 * D = p ^ e * C) :
    2 * D / (p - 1) ≡ (p ^ e - 1) / (p - 1) * R [MOD p ^ e] :=
  genus_modEq (Nat.sub_one_dvd_pow_sub_one p e) (pow_pos hp.pos _) ht hc
    (((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).pow_left e)

theorem even_modulus (hp : p.Prime) (he : 0 < e) : 2 ∣ p ^ e * (p - 1) := by
  rcases hp.eq_two_or_odd with rfl | hm
  · exact dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _
  · exact dvd_mul_of_dvd_right ⟨p / 2, by omega⟩ _

theorem genus_recovery (hp : p.Prime) (he : 0 < e)
    (ht : p - 1 ∣ 2 * D) (ht' : p - 1 ∣ 2 * D')
    (hc : R + 2 * D = p ^ e * C) (hc' : R + 2 * D' = p ^ e * C') :
    D ≡ D' [MOD p ^ e * (p - 1) / 2] := by
  have h := ((genus_modEq_pow hp ht hc).trans (genus_modEq_pow hp ht' hc').symm).mul_left' (p - 1)
  rw [Nat.mul_div_cancel' ht, Nat.mul_div_cancel' ht', mul_comm (p - 1)] at h
  apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
  rw [Nat.mul_div_cancel' (even_modulus hp he)]
  exact h

theorem genus_recovery_of_odd {f g : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    (hg : ∀ t, AnalyticAt ℝ g t) (h : SameHigherOdd f g)
    (hr : HasResidue f R) (hr' : HasResidue g R') (hp : p.Prime) (he : 0 < e)
    (ht : p - 1 ∣ 2 * D) (ht' : p - 1 ∣ 2 * D')
    (hc : R + 2 * D = p ^ e * C) (hc' : R' + 2 * D' = p ^ e * C') :
    D ≡ D' [MOD p ^ e * (p - 1) / 2] := by
  have hR : R = R' := by exact_mod_cast h.residue_eq hf hg hr hr'
  subst R'
  exact genus_recovery hp he ht ht' hc hc'

end Ramification
