/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TameCoefficient

/-! # Inversion by removing the smallest common exponent -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification.Tame

variable {s t : Multiset ℕ} {p r : ℕ} {P Q : ℚ[X]}

theorem least_common (hp : 0 < p) (hs : ∀ m ∈ s, ¬ p ∣ m) (ht : ∀ m ∈ t, ¬ p ∣ m)
    (hP : P.coeff 0 ≠ 0) (he : binomials s * expand ℚ p P = binomials t * expand ℚ p Q)
    (hne : ∃ r, r ∈ s ∨ r ∈ t) : ∃ r, r ∈ s ∧ r ∈ t := by
  classical
  let r := Nat.find hne
  have hr : r ∈ s ∨ r ∈ t := Nat.find_spec hne
  have hd : ¬ p ∣ r := hr.elim (hs r) (ht r)
  have h := first_count hp (Nat.pos_of_ne_zero (fun h : r = 0 ↦ hd (h ▸ dvd_zero p))) hd
    (fun _ hm ↦ Nat.find_min' hne (Or.inl hm)) (fun _ hm ↦ Nat.find_min' hne (Or.inr hm)) hP he
  have hi : r ∈ s ↔ r ∈ t := by rw [← Multiset.count_pos, ← Multiset.count_pos, h]
  exact ⟨r, hr.elim id hi.mpr, hr.elim hi.mp id⟩

theorem cancel_binomial (hr : 0 < r)
    (he : binomials (r ::ₘ s) * P = binomials (r ::ₘ t) * Q) :
    binomials s * P = binomials t * Q := by
  have hn : (1 - X ^ r : ℚ[X]) ≠ 0 := by
    intro h
    have h' := congrArg (eval 0) h
    simp [zero_pow hr.ne'] at h'
  rw [binomials_cons, binomials_cons, mul_assoc, mul_assoc (1 - X ^ r)] at he
  exact mul_left_cancel₀ hn he

theorem invert {s t : Multiset ℕ} (hp : 0 < p) (hs : ∀ m ∈ s, ¬ p ∣ m) (ht : ∀ m ∈ t, ¬ p ∣ m)
    (hP : P.coeff 0 ≠ 0) (he : binomials s * expand ℚ p P = binomials t * expand ℚ p Q) :
    s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hne : ∃ r, r ∈ s ∨ r ∈ t
    · obtain ⟨r, hr, hr'⟩ := least_common hp hs ht hP he hne
      obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hr
      obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hr'
      simp only [Multiset.forall_mem_cons] at hs ht
      have hpos : 0 < r := Nat.pos_of_ne_zero fun h ↦ hs.1 (h ▸ dvd_zero p)
      exact congrArg (Multiset.cons r) (ih u (Multiset.lt_cons_self u r) hs.2 ht.2
        (cancel_binomial hpos he))
    · have h₁ : s = 0 := Multiset.eq_zero_of_forall_notMem fun r h ↦ hne ⟨r, Or.inl h⟩
      have h₂ : t = 0 := Multiset.eq_zero_of_forall_notMem fun r h ↦ hne ⟨r, Or.inr h⟩
      exact h₁.trans h₂.symm

theorem binomials_add (s t : Multiset ℕ) :
    binomials (s + t) = binomials s * binomials t := by
  simp [binomials]

theorem binomials_ones (n : ℕ) :
    binomials (Multiset.replicate n 1) = (1 - X) ^ n := by
  simp [binomials, Multiset.prod_replicate]

end Ramification.Tame
