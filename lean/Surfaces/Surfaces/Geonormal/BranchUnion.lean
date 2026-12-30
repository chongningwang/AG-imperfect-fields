/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchParameters
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # The union of the stalks in a valued branch -/

public section
open AlgebraicGeometry IsLocalRing

namespace Surfaces.Geonormal.Taylor.ValuedBranch

universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {s : ℕ → PointGerm.{u}} {b : ValuedBranch K X s} {n : ℕ}

/-- A fraction in the valuation ring belongs to the current stalk as soon as
its denominator has value one, since the valuation dominates that stalk. -/
theorem quotient_of_unit {a d : X.functionField} (hd : d ∈ (b.rings n).toSubring)
    (ha : a * d ∈ (b.rings n).toSubring) (unit : b.V.valuation d = 1) :
    a ∈ (b.rings n).toSubring := by
  let D : (b.rings n).toSubring := ⟨d, hd⟩
  let i := Subring.inclusion (b.dominates n).1
  have u : IsUnit D := (b.dominates n).2.map_nonunit D ((b.V.valuation_eq_one_iff (i D)).mpr unit)
  obtain ⟨z, hz⟩ := (show D ∣ (⟨a * d, ha⟩ : (b.rings n).toSubring) from u.dvd)
  have ne : d ≠ 0 := by intro h; simp [h] at unit
  have eq : a * d = d * z.val := congrArg Subtype.val hz
  rw [mul_comm] at eq
  exact (mul_left_cancel₀ ne eq).symm ▸ z.property

/-- Divide numerator and denominator on the same chart. The new denominator
remains nonzero and the represented fraction is unchanged. -/
theorem divide_fraction {a d t : X.functionField} (ht : b.Parameter n t)
    (av : a ∈ b.V) (hd : d ∈ (b.rings n).toSubring)
    (ha : a * d ∈ (b.rings n).toSubring) (small : b.V.valuation d < 1) :
    d / t ∈ (b.rings (n + 1)).toSubring ∧ a * (d / t) ∈ (b.rings (n + 1)).toSubring := by
  refine ⟨ht.divides _ hd small, ?_⟩
  rw [← mul_div_assoc]
  apply ht.divides _ ha
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((b.V.valuation_le_one_iff _).mpr av)) small

/-- A fixed parameter factors a nonzero denominator into a power and a unit
on a later chart. An integral fraction with that denominator enters the same chart. -/
theorem factor_denominator {a d t : X.functionField} (stable : ∀ i ≥ n, b.Parameter i t)
    (av : a ∈ b.V) (hd : d ∈ (b.rings n).toSubring) (ha : a * d ∈ (b.rings n).toSubring)
    (k : ℕ) (bound : (⟨d, (b.dominates n).1 hd⟩ : b.V) ∉ maximalIdeal b.V ^ k) :
    ∃ j < k, ∃ u ∈ (b.rings (n + j)).toSubring, b.V.valuation u = 1 ∧
      d = t ^ j * u ∧ a ∈ (b.rings (n + j)).toSubring := by
  induction k generalizing n d with
  | zero => simp at bound
  | succ k ih =>
    have ht := stable n le_rfl
    rcases (b.V.valuation_le_one_iff d).mpr ((b.dominates n).1 hd) |>.lt_or_eq with small | unit
    · obtain ⟨hd', ha'⟩ := divide_fraction ht av hd ha small
      have nextBound : (⟨d / t, (b.dominates _).1 hd'⟩ : b.V) ∉ maximalIdeal b.V ^ k := by
        intro h
        apply bound
        let T : b.V := ⟨t, (b.dominates n).1 ht.mem⟩
        have mt := (b.V.valuation_lt_one_iff T).mpr ht.small
        rw [pow_succ]
        exact (show (⟨d / t, (b.dominates _).1 hd'⟩ : b.V) * T =
          ⟨d, (b.dominates n).1 hd⟩ from Subtype.ext (div_mul_cancel₀ _ ht.ne)) ▸
            Ideal.mul_mem_mul h mt
      obtain ⟨j, hj, u, hu, vu, eq, mem⟩ :=
        ih (fun i hi ↦ stable i (by omega)) hd' ha' nextBound
      rw [Nat.add_right_comm] at hu mem
      refine ⟨j + 1, Nat.succ_lt_succ hj, u, ?_, vu, ?_, ?_⟩
      · simpa only [Nat.add_assoc] using hu
      · rw [(div_eq_iff ht.ne).mp eq, pow_succ]
        ring
      · simpa only [Nat.add_assoc] using mem
    · exact ⟨0, Nat.zero_lt_succ _, d, hd, unit, by simp, quotient_of_unit hd ha unit⟩

/-- Every element of the function field admits a nonzero denominator in every
stalk, since all the stalks contain the initial local ring. -/
theorem exists_denominator (b : ValuedBranch K X s) (n : ℕ) (a : X.functionField) :
    ∃ d ∈ (b.rings n).toSubring, d ≠ 0 ∧ a * d ∈ (b.rings n).toSubring := by
  let R := X.presheaf.stalk b.center
  obtain ⟨x, y, hy, eq⟩ := IsFractionRing.div_surjective R a
  have mem (r : R) : algebraMap R X.functionField r ∈ (b.rings n).toSubring := by
    apply (b.strict.monotone (Nat.zero_le n)).1
    rw [b.initial]
    exact ⟨r, rfl⟩
  have ne := map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R X.functionField) hy
  exact ⟨_, mem y, ne, (div_eq_iff ne).mp eq ▸ mem x⟩

section Noetherian
variable [IsNoetherianRing b.V]

private theorem division_bound (D : b.V) (ne : D.val ≠ 0) :
    ∃ k : ℕ, D ∉ maximalIdeal b.V ^ k := by
  by_contra! h
  have H := Ideal.mem_iInf.mpr h
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot] at H
  exact ne (congrArg Subtype.val H)

/-- Krull intersection gives a finite division bound for each nonzero element. -/
theorem factor_on_later_chart {d t : X.functionField} (stable : ∀ i ≥ n, b.Parameter i t)
    (hd : d ∈ (b.rings n).toSubring) (ne : d ≠ 0) :
    ∃ j : ℕ, ∃ u ∈ (b.rings (n + j)).toSubring, b.V.valuation u = 1 ∧ d = t ^ j * u := by
  let D : b.V := ⟨d, (b.dominates n).1 hd⟩
  obtain ⟨k, hk⟩ := division_bound (b := b) D ne
  obtain ⟨j, _, u, hu, vu, eq, _⟩ :=
    factor_denominator stable b.V.one_mem hd (by rwa [one_mul]) k hk
  exact ⟨j, u, hu, vu, eq⟩

/-- Every element of the Noetherian valuation ring occurs in a branch stalk. -/
theorem mem_later_chart {a : X.functionField} (ha : a ∈ b.V) :
    ∃ i, a ∈ (b.rings i).toSubring := by
  obtain ⟨N, t, stable⟩ := b.eventually_fixed_parameter
  obtain ⟨d, hd, ne, ad⟩ := b.exists_denominator N a
  let D : b.V := ⟨d, (b.dominates N).1 hd⟩
  obtain ⟨k, hk⟩ := division_bound (b := b) D ne
  obtain ⟨j, _, _, _, _, _, mem⟩ := factor_denominator stable ha hd ad k hk
  exact ⟨N + j, mem⟩

/-- The directed union of the branch stalks is the dominating valuation ring. -/
theorem union_eq_valuation (b : ValuedBranch K X s) [IsNoetherianRing b.V] :
    (⨆ i, (b.rings i).toSubring) = b.V.toSubring := by
  refine le_antisymm (iSup_le fun n ↦ (b.dominates n).1) ?_
  intro a ha
  obtain ⟨i, hi⟩ := mem_later_chart (b := b) ha
  exact (le_iSup (fun i ↦ (b.rings i).toSubring) i) hi

/-- The stable exceptional parameter generates the valuation maximal ideal. -/
theorem stable_generates {t : X.functionField} (stable : ∀ i ≥ n, b.Parameter i t) :
    maximalIdeal b.V = Ideal.span {(⟨t, (b.dominates n).1 (stable n le_rfl).mem⟩ : b.V)} := by
  let T : b.V := ⟨t, (b.dominates n).1 (stable n le_rfl).mem⟩
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr
    ((b.V.valuation_lt_one_iff T).mpr (stable n le_rfl).small))
  intro a ha
  obtain ⟨i, hi⟩ := mem_later_chart (b := b) a.property
  have ht := stable (max n i) (le_max_left _ _)
  have mem := ht.divides a.val ((b.strict.monotone (le_max_right n i)).1 hi)
    ((b.V.valuation_lt_one_iff a).mp ha)
  exact Ideal.mem_span_singleton.mpr
    ⟨⟨_, (b.dominates _).1 mem⟩, Subtype.ext (mul_div_cancel₀ _ ht.ne).symm⟩

/-- A Noetherian valuation dominating a branch is a DVR. -/
theorem isDVR (b : ValuedBranch K X s) [IsNoetherianRing b.V] :
    IsDiscreteValuationRing b.V := by
  obtain ⟨a, _, nz, small⟩ := b.initial_nonunit
  let A : b.V := ⟨a, b.V.mem_of_valuation_le_one _ small.le⟩
  have nf : ¬ IsField b.V := by
    intro field
    have h := (b.V.valuation_lt_one_iff A).mpr small
    rw [isField_iff_maximalIdeal_eq.mp field, Ideal.mem_bot] at h
    exact nz (congrArg Subtype.val h)
  obtain ⟨n, t, stable⟩ := b.eventually_fixed_parameter
  exact ((IsDiscreteValuationRing.TFAE b.V nf).out 1 5).mpr
    (show (maximalIdeal b.V).IsPrincipal from ⟨_, stable_generates stable⟩)

end Noetherian
end Surfaces.Geonormal.Taylor.ValuedBranch
