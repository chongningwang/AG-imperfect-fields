/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorResidue
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A separating functional at the conductor (Lemma 2.9) -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (exists_irreducible associated_pow_irreducible)

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

/-- A functional zero on A whose product pairing on B has radical equal to the conductor. -/
structure ConductorForm where
  form : Dual k B
  vanishes : ∀ x ∈ A, form x = 0
  detects : ∀ x, (∀ y, form (x * y) = 0) → x ∈ maximalIdeal B ^ conductorOrder A

theorem conductor_mem {x : B} (hx : x ∈ maximalIdeal B ^ conductorOrder A) : x ∈ A :=
  (conductorOrder_le A _).mp le_rfl x hx

theorem conductor_iff (x : B) :
    x ∈ maximalIdeal B ^ conductorOrder A ↔ ∀ y, x * y ∈ A := by
  constructor
  · exact fun hx y ↦ conductor_mem A (Ideal.mul_mem_right y _ hx)
  · intro h
    by_cases hz : x = 0
    · simp [hz]
    obtain ⟨t, ht⟩ := exists_irreducible B
    obtain ⟨n, hn⟩ := associated_pow_irreducible hz ht
    have hc : conductorOrder A ≤ n := by
      rw [conductorOrder_le_pow A ht]
      obtain ⟨u, hu⟩ := hn.dvd
      intro y
      rw [hu, mul_assoc]
      exact h _
    apply Ideal.pow_le_pow_right hc
    rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hn.symm.dvd

theorem conductorForm_exists : Nonempty (ConductorForm A) := by
  by_cases h : conductorOrder A = 0
  · exact ⟨⟨0, fun _ _ ↦ rfl, fun x _ ↦ by simp [h]⟩⟩
  obtain ⟨t, ht⟩ := exists_irreducible B
  have hn : ¬ conductorOrder A ≤ conductorOrder A - 1 := by omega
  rw [conductorOrder_le] at hn
  push Not at hn
  obtain ⟨z, hz, ha⟩ := hn
  obtain ⟨l, hl, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show z ∉ A.toSubmodule from ha) inferInstance
  refine ⟨⟨l, fun x hx ↦ show l x ∈ (⊥ : Submodule k k) by
    rw [← hm]; exact ⟨x, hx, rfl⟩, fun x hx ↦ ?_⟩⟩
  by_contra hbad
  have hdiv : x ∣ z := by
    have hn : x ≠ 0 := by rintro rfl; simp at hbad
    obtain ⟨m, he⟩ := associated_pow_irreducible hn ht
    rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz hbad
    have hm : m < conductorOrder A := by
      by_contra! hle
      exact hbad ((pow_dvd_pow t hle).trans he.symm.dvd)
    exact he.dvd.trans ((pow_dvd_pow t (by omega : m ≤ conductorOrder A - 1)).trans hz)
  obtain ⟨y, rfl⟩ := hdiv
  exact hl (hx y)

namespace ConductorForm

variable {A} (l : ConductorForm A)

def mul : B →ₗ[k] Dual k B where
  toFun x := l.form.comp (LinearMap.mulLeft k x)
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp

theorem ker_mul :
    LinearMap.ker l.mul = (maximalIdeal B ^ conductorOrder A).restrictScalars k := by
  ext x
  exact ⟨fun hx ↦ l.detects x fun y ↦ LinearMap.congr_fun hx y,
    fun hx ↦ LinearMap.ext fun y ↦ l.vanishes _ ((conductor_iff A x).mp hx y)⟩

end ConductorForm

end Ramification.Normalization
