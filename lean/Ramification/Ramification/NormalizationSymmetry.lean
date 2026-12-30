/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorPowers
public import Ramification.BranchVanishing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The normalization functional equation (Theorem 2.10) -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open PowerSeries

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

variable {A} {q : ℕ} (p : Parameter A q)

namespace Parameter

variable [FiniteDimensional k (ResidueField B)]
  (he : finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule))

include he in
theorem twice_slope : 2 * deriv p.loss 0 = conductorOrder A := by
  apply mul_left_cancel₀ (show (finrank k (ResidueField B) : ℝ) ≠ 0 by
    exact_mod_cast (finrank_pos (R := k) (M := ResidueField B)).ne')
  rw [mul_left_comm, p.weighted_slope]
  exact_mod_cast he.symm

include he in
theorem functional (hd : q ∣ conductorOrder A) (t : ℝ) :
    p.loss t - p.loss (-t) = (q : ℝ) * (conductorOrder A ⌈/⌉ q : ℕ) * t := by
  let _ := p.algebra
  have := p.finite
  obtain ⟨hb, _, hr, hs⟩ := p.free_rank
  obtain ⟨a, ha, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted p.lattice.toSubmodule (hs.trans hr.symm)
  obtain ⟨g⟩ := DVR.gorenstein_iff_generator.mp (p.gorenstein_of_colength he)
  have h := DVR.pairs_of_eq g s irreducible_X p.conductorExponent ha
    (p.conductor_eq_iff.mpr hd)
  have : NeZero (finrank k⟦X⟧ B) := ⟨by rw [hr]; exact (mul_pos p.hq finrank_pos).ne'⟩
  change DVR.scaledLoss p.lattice.toSubmodule.subtype q t -
    DVR.scaledLoss p.lattice.toSubmodule.subtype q (-t) = _
  rw [DVR.scaledLoss, DVR.scaledLoss, mul_neg, s.loss_eq,
    functional_of_even a _ (centered_even a _ h)]
  ring

theorem analytic (t : ℝ) : AnalyticAt ℝ p.loss t := by
  let _ := p.algebra
  have := p.finite
  have := p.free_rank.1
  exact DVR.scaledLoss_analytic _ _ _

include he in
theorem odd_iff : HigherOddVanish p.loss ↔ q ∣ conductorOrder A := by
  constructor
  · intro h
    have hz := residue_zero_of_vanish p.analytic p.residue h
    rw [p.twice_slope he, sub_eq_zero] at hz
    exact ⟨_, by exact_mod_cast hz.symm⟩
  · exact fun hd ↦ higherOdd_of_linear p.analytic (p.functional he hd)

include he in
theorem functional_iff :
    (∀ t, p.loss t - p.loss (-t) = (q : ℝ) * (conductorOrder A ⌈/⌉ q : ℕ) * t) ↔
      q ∣ conductorOrder A :=
  ⟨fun h ↦ (p.odd_iff he).mp (higherOdd_of_linear p.analytic h), p.functional he⟩

end Parameter

end Ramification.Normalization
