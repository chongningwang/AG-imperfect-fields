/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorQuotient
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Changing parameters in the self-annihilator argument -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (length_quotient_pow_maximalIdeal)

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B]
  {A : Subalgebra k B} {u v : B} {f g : Dual k B}

namespace ParameterForm

theorem divide (h : ParameterForm A (u * v) f) (hu : u ≠ 0) (ha : u ∈ A) :
    ParameterForm A v (f.comp (LinearMap.mulLeft k u)) := by
  constructor
  · intro a ha'
    change f (u * (v * a)) = 0
    rw [← mul_assoc, h.1 _ ha']
  · intro x hx he
    obtain ⟨a, ha', he'⟩ := h.2 _ (A.mul_mem ha hx)
      (fun y hy ↦ by rw [mul_assoc]; exact he y hy)
    rw [mul_assoc] at he'
    exact ⟨a, ha', mul_left_cancel₀ hu he'⟩

theorem multiply (h : ParameterForm A u f) (hu : u ≠ 0) (ha : u ∈ A)
    (hg : ∀ b, g (v * b) = f b) (hn : ∃ n : ℕ, ∃ a ∈ A, u ^ n = v * a) :
    ParameterForm A (u * v) g := by
  constructor
  · intro a ha'
    rw [mul_comm u, mul_assoc, hg, h.1 _ ha']
  · intro x hx he
    have step (z : B) (hz : ∀ y ∈ A, g (z * y) = 0) (hd : ∃ b ∈ A, z = v * b) :
        ∃ a ∈ A, z = u * v * a := by
      obtain ⟨b, hb, rfl⟩ := hd
      obtain ⟨a, hA, heq⟩ := h.2 b hb fun y hy ↦ by
        rw [← hg, ← mul_assoc, hz _ hy]
      exact ⟨a, hA, by rw [heq, mul_comm u v, mul_assoc]⟩
    obtain ⟨n, a, ha', he'⟩ := hn
    have H (m : ℕ) (hd : ∃ b ∈ A, u ^ m * x = v * b) :
        ∃ a ∈ A, x = u * v * a := by
      induction m with
      | zero =>
        rw [pow_zero, one_mul] at hd
        exact step _ he hd
      | succ m ih =>
        obtain ⟨b, hb, h₁⟩ := step _ (fun y hy ↦ by
          rw [mul_comm _ x, mul_assoc, he _ (A.mul_mem (A.pow_mem ha _) hy)]) hd
        rw [pow_succ', mul_assoc, mul_assoc u v] at h₁
        exact ih ⟨b, hb, mul_left_cancel₀ hu h₁⟩
    exact H n ⟨a * x, A.mul_mem ha' hx, by rw [he', mul_assoc]⟩

theorem change (h : ParameterForm A u f) (hu : u ≠ 0) (ha : u ∈ A) (hv : v ≠ 0)
    (hn : ∃ n : ℕ, ∃ a ∈ A, u ^ n = v * a) : ∃ g, ParameterForm A v g := by
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.mulLeft k v) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hv))
  have hg (b : B) : f.comp l (v * b) = f b := congrArg f (LinearMap.congr_fun hl b)
  exact ⟨_, (h.multiply hu ha hg hn).divide hu ha⟩

variable [IsDiscreteValuationRing B] [FiniteDimensional k (B ⧸ A.toSubmodule)]

theorem conductor_power (hn : ¬ IsUnit u) {t : B} (ht : Irreducible t) :
    ∃ n : ℕ, ∃ a ∈ A, u ^ n = t ^ conductorOrder A * a := by
  have hm : u ∈ maximalIdeal B := hn
  have h := Ideal.pow_mem_pow hm (conductorOrder A)
  rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  obtain ⟨a, he⟩ := h
  refine ⟨conductorOrder A + conductorOrder A, u ^ conductorOrder A * a,
    conductor_mem A (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm _)), ?_⟩
  rw [pow_add, mul_left_comm (t ^ _), ← he]

theorem colength [FiniteDimensional k (ResidueField B)] (h : ParameterForm A u f)
    (hu : u ≠ 0) (ha : u ∈ A) (hn : ¬ IsUnit u) :
    finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨g, hg⟩ := h.change hu ha (pow_ne_zero _ ht.ne_zero) (conductor_power hn ht)
  exact ConductorQuotient.colength_of_perfect ht
    (ConductorQuotient.perfect_of_parameter_form ht hg)

end ParameterForm

end Ramification.Normalization
