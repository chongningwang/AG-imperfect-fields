/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateSaturation

/-! # Successive adjunctions of constants in a fixed ambient DVR -/

@[expose] public section
noncomputable section

open Module

namespace Curves.TateLocal

variable {D B : Type*} [CommRing D] [CommRing B] [Algebra D B]
  {S T : Subalgebra D B} {p : ℕ} {y : B}

/-- A simple step, with a power basis over the preceding order. -/
structure PowerStep (S T : Subalgebra D B) (p : ℕ) (y : B) : Prop where
  power : y ^ p ∈ S
  adjoin : T = (Algebra.adjoin S {y}).restrictScalars D
  independent : LinearIndependent S (fun i : Fin p ↦ y ^ i.val)

namespace PowerStep

variable (h : PowerStep S T p y)

include h in
theorem le : S ≤ T := by
  intro x hx
  rw [h.adjoin]
  exact (Algebra.adjoin S {y}).algebraMap_mem ⟨x, hx⟩

include h in
theorem mem : y ∈ T := by
  rw [h.adjoin]
  exact Algebra.subset_adjoin (Set.mem_singleton _)

include h in
theorem coeffs [Fact p.Prime] (z : B) :
    z ∈ T ↔ ∃ c : Fin p → B, (∀ i, c i ∈ S) ∧ ∑ i, c i * y ^ i.val = z := by
  rw [h.adjoin]
  change z ∈ (Algebra.adjoin S {y}).toSubmodule ↔ _
  rw [← span_powers_eq (p := p) (show ∃ a : S, algebraMap S B a = y ^ p from
    ⟨⟨_, h.power⟩, rfl⟩), Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ c i, fun i ↦ (c i).property, hc⟩,
    fun ⟨c, hc, he⟩ ↦ ⟨fun i ↦ ⟨c i, hc i⟩, he⟩⟩

include h in
theorem powers [CharP B p] [Fact p.Prime] {z : B} (hz : z ∈ T) : z ^ p ∈ S := by
  obtain ⟨c, hc, rfl⟩ := (h.coeffs z).mp hz
  rw [← frobenius_def, map_sum]
  apply Subalgebra.sum_mem
  intro i _
  rw [frobenius_def, mul_pow, ← pow_mul, mul_comm i.val, pow_mul]
  exact S.mul_mem (S.pow_mem (hc i) _) (S.pow_mem h.power _)

include h in
theorem saturation_powers [IsDomain B] [CharP B p] [Fact p.Prime]
    {z : B} (hz : z ∈ saturation T) : z ^ p ∈ saturation S := by
  obtain ⟨a, ha, hn, he⟩ := hz
  exact ⟨_, h.powers ha, pow_ne_zero _ hn, by rw [← mul_pow]; exact h.powers he⟩

end PowerStep

end Curves.TateLocal
