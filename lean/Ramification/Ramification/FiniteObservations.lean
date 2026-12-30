/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.DeltaRecovery

public import Mathlib.RingTheory.Artinian.Module

/-! # Finite detection of higher odd derivatives -/

@[expose] public section
noncomputable section

namespace Ramification

def oddSequence (f : ℝ → ℝ) (r : ℕ) : ℝ := iteratedDeriv (2 * (r + 1) + 1) f 0

theorem oddSequence_eq {f g : ℝ → ℝ} :
    oddSequence f = oddSequence g ↔ SameHigherOdd f g := by
  constructor
  · intro h r hr
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact congrFun h n
  · exact fun h ↦ funext fun n ↦ h (n + 1) (by omega)

theorem oddSequence_add {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    oddSequence (f + g) = oddSequence f + oddSequence g := by
  funext n
  exact iteratedDeriv_add hf.contDiffAt hg.contDiffAt

def prefixKernel (U : Submodule ℝ (ℕ → ℝ)) (n : ℕ) : Submodule ℝ U where
  carrier := {x | ∀ i < n, x.val i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun {x y} hx hy i hi ↦ by
    change x.val i + y.val i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := fun c x hx i hi ↦ by
    change c * x.val i = 0
    rw [hx i hi, mul_zero]

theorem finite_prefix (U : Submodule ℝ (ℕ → ℝ)) [FiniteDimensional ℝ U] :
    ∃ n : ℕ, ∀ x ∈ U, ∀ y ∈ U, (∀ i < n, (x : ℕ → ℝ) i = y i) → x = y := by
  let F : ℕ →o (Submodule ℝ U)ᵒᵈ :=
    ⟨fun n ↦ OrderDual.toDual (prefixKernel U n),
      fun _ _ h _ hx i hi ↦ hx i (hi.trans_le h)⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes F
  refine ⟨n, fun x hx y hy h ↦ ?_⟩
  let z : U := ⟨x - y, U.sub_mem hx hy⟩
  have hz : z ∈ prefixKernel U n := fun i hi ↦ sub_eq_zero.mpr (h i hi)
  funext i
  have he : prefixKernel U n = prefixKernel U (n + i + 1) := hn _ (by omega)
  rw [he] at hz
  exact sub_eq_zero.mp (hz i (by omega))

theorem finite_odd_prefix (s : Set (ℕ → ℝ)) (hs : s.Finite) :
    ∃ n : ℕ, ∀ f g : ℝ → ℝ, oddSequence f ∈ Submodule.span ℝ s →
      oddSequence g ∈ Submodule.span ℝ s →
      (∀ r, 1 ≤ r → r ≤ n → iteratedDeriv (2 * r + 1) f 0 = iteratedDeriv (2 * r + 1) g 0) →
      SameHigherOdd f g := by
  have := FiniteDimensional.span_of_finite ℝ hs
  obtain ⟨n, hn⟩ := finite_prefix (Submodule.span ℝ s)
  exact ⟨n, fun f g hf hg h ↦ oddSequence_eq.mp
    (hn _ hf _ hg fun i hi ↦ h (i + 1) (by omega) hi)⟩

end Ramification
