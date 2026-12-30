/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.JacobianDetection

/-! # Fixed denominators in successive localized blowup charts -/

public section

open IsLocalRing

namespace Surfaces.Eff

namespace DoublePoint

open QuadraticTransform

section

variable {R : Type*} [CommRing R] [IsLocalRing R] {x f : R}

/-- The equation divided by the square of the denominator belongs to the chart. -/
theorem chart_equation (hx : x ∈ maximalIdeal R) (hf : f ∈ maximalIdeal R ^ 2) :
    let g := algebraMap R (Chart x)
    ∃ f' : Chart x, g f = g x ^ 2 * f' := by
  intro g
  have mem := Ideal.mem_map_of_mem g hf
  have eq : (maximalIdeal R).map g = Ideal.span {g x} :=
    Ideal.map_algebraMap_affineBlowup (S := Localization.Away x) hx
  rw [Ideal.map_pow, eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at mem
  exact mem

/-- Passing to a point of a chart preserves the ambient domain and denominator. -/
theorem chart_denominator [IsDomain R] (nz : x ≠ 0) (P : PrimeSpectrum (Chart x)) :
    let B := Localization.AtPrime P.asIdeal
    let g := (algebraMap (Chart x) B).comp (algebraMap R (Chart x))
    IsDomain B ∧ g x ≠ 0 := by
  intro B g
  have := Localization.Away.isDomain nz
  have : IsDomain (Chart x) := inferInstance
  have inj : Function.Injective (algebraMap R (Chart x)) := by
    intro a b e
    apply IsLocalization.injective (Localization.Away x)
      (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
    exact congrArg Subtype.val e
  have inj' : Function.Injective g :=
    (IsLocalization.injective B P.asIdeal.primeCompl_le_nonZeroDivisors).comp inj
  exact ⟨inferInstance, fun z ↦ nz (inj' (z.trans (map_zero g).symm))⟩

/-- Prepend an actual localized chart to a tail using the same denominator. -/
theorem Tail.chart [IsDomain R] (nz : x ≠ 0) (P : PrimeSpectrum (Chart x)) :
    let B := Localization.AtPrime P.asIdeal
    let g := (algebraMap (Chart x) B).comp (algebraMap R (Chart x))
    ∀ {f' : B} {n : ℕ}, g f = g x ^ 2 * f' → Tail (g x) f' n → Tail x f (n + 1) := by
  intro B g f' n eq t
  obtain ⟨dom, nonzero⟩ := chart_denominator nz P
  exact Tail.step (B := B) (x := x) (f' := f') g (scales_chart x P) nonzero eq t

end

variable {R : Type*} [CommRing R] {x f : R}

/-- All sufficiently long fixed-parameter sequences fail to end at a singular equation. -/
theorem no_fixed_chart [IsRegularLocalRing R]
    [IsDomain (R ⧸ Ideal.span {f})] [IsIntegrallyClosed (R ⧸ Ideal.span {f})]
    (k : Type*) [Field k] [Algebra k R] [Algebra.EssFiniteType k R]
    (p : ℕ) [Fact p.Prime] [CharP k p] (nz : f ≠ 0)
    (dim : ringKrullDim (R ⧸ Ideal.span {f}) = 2) (hx : x ∈ maximalIdeal R) :
    ¬ ∀ n, Tail x f n := by
  obtain ⟨N, bound⟩ := bounded_tail k p nz dim
  exact fun t ↦ (lt_irrefl N) (bound x hx N (t N))

end DoublePoint

end Surfaces.Eff
