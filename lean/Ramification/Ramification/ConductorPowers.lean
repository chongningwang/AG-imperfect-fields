/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GorensteinColength
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The conductor and the rounded power lattice (Theorem 2.10) -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open PowerSeries

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

variable {A} {q : ℕ} (p : Parameter A q)

namespace Parameter

theorem power_iff (m : ℕ) :
    letI := p.algebra
    ∀ x : p.lattice, x ∈ DVR.powerLattice p.lattice X m ↔
      x.val ∈ maximalIdeal B ^ (q * m) := by
  let _ := p.algebra
  intro x
  rw [DVR.mem_powerLattice, p.ht.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, pow_mul]
  simp only [Algebra.smul_def, map_pow]
  change (∃ b, p.eval X ^ m * b = x.val) ↔ _
  rw [p.he]
  exact exists_congr fun _ ↦ eq_comm

theorem conductor_eq_iff :
    letI := p.algebra
    DVR.conductor p.lattice = DVR.powerLattice p.lattice X (conductorOrder A ⌈/⌉ q) ↔
      q ∣ conductorOrder A := by
  let _ := p.algebra
  let m := conductorOrder A ⌈/⌉ q
  constructor
  · intro h
    have ht : p.t ^ conductorOrder A ∈ maximalIdeal B ^ conductorOrder A :=
      Ideal.pow_mem_pow p.ht.not_isUnit _
    let x : p.lattice := ⟨_, conductor_mem A ht⟩
    have hx : x ∈ DVR.conductor p.lattice := (conductor_iff A _).mp ht
    rw [h, p.power_iff] at hx
    have hl : q * m ≤ conductorOrder A := by
      rw [p.ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
      exact (pow_dvd_pow_iff p.ht.ne_zero p.ht.not_isUnit).mp hx
    exact ⟨m, le_antisymm ((ceilDiv_le_iff_le_mul p.hq).mp le_rfl) hl⟩
  · rintro ⟨n, hn⟩
    have he : q * m = conductorOrder A := by
      refine le_antisymm ?_ ((ceilDiv_le_iff_le_mul p.hq).mp le_rfl)
      exact (Nat.mul_le_mul_left q ((ceilDiv_le_iff_le_mul p.hq).mpr hn.le)).trans hn.ge
    ext x
    rw [p.power_iff, show q * _ = _ from he]
    exact (conductor_iff A _).symm

theorem rounding_lt {q : ℕ} (hq : 0 < q) (c : ℕ) : q * (c ⌈/⌉ q) < q + c := by
  cases h : c ⌈/⌉ q with
  | zero => simp [hq]
  | succ n =>
    have hn : ¬ c ≤ q * n := by rw [← ceilDiv_le_iff_le_mul hq, h]; omega
    rw [mul_add, mul_one]
    omega

theorem conductor_step :
    letI := p.algebra
    ∀ x ∈ DVR.conductor p.lattice,
      (X : k⟦X⟧) • x ∈ DVR.powerLattice p.lattice X (conductorOrder A ⌈/⌉ q) := by
  let _ := p.algebra
  intro x hx
  rw [p.power_iff]
  apply Ideal.pow_le_pow_right (rounding_lt p.hq (conductorOrder A)).le
  rw [pow_add]
  change p.eval X * x.val ∈ _
  rw [p.he]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow p.ht.not_isUnit _) ((conductor_iff A _).mpr hx)

end Parameter

end Ramification.Normalization
