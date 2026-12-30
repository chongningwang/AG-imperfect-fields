/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateTensor

/-! # Spans of powers in a tower of local rings -/

@[expose] public section
noncomputable section

open Module

namespace Curves.PowerSpan

variable (k : Type*) [Field k] {C : Type*} [CommRing C] [Algebra k C]

def powers (q : ℕ) (C : Type*) [CommRing C] [Algebra k C] : Submodule k C :=
  Submodule.span k (Set.range (fun x : C ↦ x ^ q))

def Lifts (q : ℕ) (C : Type*) [CommRing C] [Algebra k C] : Prop :=
  ∀ f : C →ₗ[k] C, ∃ g : C →ₗ[k] C, ∀ x, g (x ^ q) = (f x) ^ q

variable {q r : ℕ}

theorem pow_mem (q : ℕ) (x : C) : x ^ q ∈ powers k q C :=
  Submodule.subset_span ⟨x, rfl⟩

variable {k}

theorem mul_mem {x y : C} (hx : x ∈ powers k q C) (hy : y ∈ powers k q C) :
    x * y ∈ powers k q C := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨y, rfl⟩ := hy; rw [← mul_pow]; exact pow_mem _ _ _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul a _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h

theorem map_mem {D : Type*} [CommRing D] [Algebra k D] (f : D →ₐ[k] C)
    {x : D} (hx : x ∈ powers k q D) : f x ∈ powers k q C := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; rw [map_pow]; exact pow_mem _ _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

theorem lift_mem {f g : C →ₗ[k] C} (hg : ∀ x, g (x ^ r) = (f x) ^ r)
    (hf : ∀ x, f (x ^ q) = 0) (hr : 0 < r) :
    powers k (q * r) C ≤ LinearMap.ker g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  change g (x ^ (q * r)) = 0
  rw [pow_mul, hg, hf, zero_pow hr.ne']

theorem pow_mem_mul {p e : ℕ} [ExpChar C p] {x : C} (hx : x ∈ powers k q C) :
    x ^ p ^ e ∈ powers k (q * p ^ e) C := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; rw [← pow_mul]; exact pow_mem _ _ _
  | zero => rw [zero_pow (pow_pos (expChar_pos C p) e).ne']; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ =>
    rw [add_pow_expChar_pow]; exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h =>
    rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ h

end Curves.PowerSpan
