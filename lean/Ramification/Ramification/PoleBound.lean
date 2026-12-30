/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.PoleLoss
public import Curves.ArtinFactor

/-! # A pole and a degree bound force a simple Artin–Schreier extension -/

@[expose] public section
noncomputable section

open IsDiscreteValuationRing Module IntermediateField

namespace Ramification.ArtinSchreier

universe u

variable (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field F] [Field E]
  [Algebra O F] [IsFractionRing O F] [Algebra F E] [Algebra O E] [IsScalarTower O F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E] {p n : ℕ} [Fact p.Prime]
  {a : O} (ha : addVal O a = n) (hn : ¬ p ∣ n)

include ha hn

theorem degree_forced {z : E} (hz : z ^ p - z = algebraMap F E ((algebraMap O F a)⁻¹))
    (hd : finrank F E ≤ p) : finrank F E = p := by
  let := Dedekind.integralClosure_dvr O F E
  have := IsIntegralClosure.finite O F E (integralClosure O E)
  have : IsTorsionFree O E := IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E (integralClosure O E)
  have hr := IsIntegralClosure.rank O F E (integralClosure O E)
  obtain ⟨x, hx⟩ := pole_inverse O F E ha hz
  exact hr.symm.trans (pole_degree ha hn hx (hr.le.trans hd)).2.1

theorem obstruction (b : F) : b ^ p - b ≠ (algebraMap O F a)⁻¹ := by
  intro hb
  have hp := (Fact.out : p.Prime).one_lt
  have h := degree_forced O F F ha hn (z := b) (by simpa using hb)
    (by rw [Module.finrank_self]; exact hp.le)
  rw [Module.finrank_self] at h
  omega

variable [CharP O p] {z : E} (hz : z ^ p - z = algebraMap F E ((algebraMap O F a)⁻¹))
  (hd : finrank F E ≤ p)
include hz hd

omit [CharP O p] in
theorem pole_simple : adjoin F {z} = ⊤ :=
  Curves.Cover.artin_generator (degree_forced O F E ha hn hz hd) hz (obstruction O F ha hn)

theorem bounded_loss (t : ℝ) :
    Real.exp (-Dedekind.separableLoss O F E t) =
      EvenSigns.geometric p (↑(n + 1) * t) / p :=
  lemmaFourSixOne O F E ha hn hz (pole_simple O F E ha hn hz hd) t

end Ramification.ArtinSchreier
