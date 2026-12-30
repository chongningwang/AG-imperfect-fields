/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CuspPolynomial
public import Mathlib.RingTheory.PowerSeries.Expand

/-! # The completed cusp algebra over a power series parameter -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification.Cusp

open Curves.Cusp Normalization

section

variable (k : Type*) [Field k] {B : Type*} [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra k B] [Algebra k⟦X⟧ B] [IsScalarTower k k⟦X⟧ B]
  [FiniteDimensional k (ResidueField B)]
  {u : B} {p q : ℕ} (hu : Irreducible u) (ht : algebraMap k⟦X⟧ B X = u ^ q)
  (hr : finrank k (ResidueField B) = 1) (hpq : p ∣ q) (hq : 0 < q)

include hu ht hr hpq hq

theorem factor (t : ℝ) :
    letI := finite_algebra k hu ht hr hpq hq
    Real.exp (-(parameter k hu ht hq p).loss t) =
      EvenSigns.geometric p (q * t) / p := by
  let := finite_algebra k hu ht hr hpq hq
  have hp := Nat.pos_of_dvd_of_pos hpq hq
  have hd := Nat.div_pos (Nat.le_of_dvd hq hpq) hp
  rw [Parameter.loss_apply, polynomial_eval k hu ht hr hpq hq, Parameter.polynomial_one,
    hr, mul_one, neg_neg, Real.exp_log (div_pos (mul_pos (Nat.cast_pos.mpr hd)
      (EvenSigns.geometric_pos hp _)) (Nat.cast_pos.mpr hq))]
  have he : ((q / p : ℕ) : ℝ) * p = q := by exact_mod_cast Nat.div_mul_cancel hpq
  rw [div_eq_div_iff (by positivity) (by positivity), mul_right_comm, he, mul_comm]

variable (v : k⟦X⟧ →ₐ[k] B) (hv : v X = u ^ p)

include hv in
theorem algebra_eq (hsub : ∀ x : k⟦X⟧, algebraMap k⟦X⟧ B x ∈ Set.range v) :
    algebra k u p q = Algebra.adjoin k (insert (u ^ (q + 1)) (Set.range v)) := by
  have hp := Nat.pos_of_dvd_of_pos hpq hq
  let := finite_algebra k hu ht hr hpq hq
  apply le_antisymm
  · intro x hx
    change x ∈ Algebra.adjoin k⟦X⟧ {u ^ p, u ^ (q + 1)} at hx
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      apply Algebra.subset_adjoin
      rcases ha with rfl | h
      · exact Set.mem_insert_of_mem _ ⟨_, hv⟩
      · exact Set.mem_insert_iff.mpr (.inl (Set.mem_singleton_iff.mp h))
    | algebraMap a => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hsub a))
    | add _ _ _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul _ _ _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  · apply Algebra.adjoin_le
    rintro y (rfl | ⟨x, rfl⟩)
    · exact (show u ^ (q + 1) ∈ ring k⟦X⟧ u p q from Algebra.subset_adjoin (by simp))
    · apply parameter_mem _ hu hp _ v hv x
      exact (show u ^ p ∈ ring k⟦X⟧ u p q from Algebra.subset_adjoin (by simp))

theorem intrinsic [IsAdicComplete (maximalIdeal B) B] {A : Subalgebra k B}
    (he : A = algebra k u p q) (ha : ∀ b : B, b ^ q ∈ A) :
    ∃ _ : Module.Finite k (B ⧸ A.toSubmodule), ∀ t : ℝ,
      Real.exp (-Normalization.loss hq ha t) = EvenSigns.geometric p (q * t) / p := by
  subst A
  let := finite_algebra k hu ht hr hpq hq
  exact ⟨inferInstance, fun t ↦ by
    rw [Normalization.loss_eq hq ha (parameter k hu ht hq p)]
    exact factor k hu ht hr hpq hq t⟩

end

variable (k : Type*) [Field k] {p q : ℕ} (hp : 0 < p)

def completed (q : ℕ) : Subalgebra k k⟦X⟧ :=
  Algebra.adjoin k (insert (X ^ (q + 1)) (Set.range (expand p hp.ne')))

theorem expand_mem (hpq : p ∣ q) (hq : 0 < q) (x : k⟦X⟧) :
    expand q hq.ne' x ∈ Set.range (expand p hp.ne') := by
  obtain ⟨d, rfl⟩ := hpq
  have hd : d ≠ 0 := by intro h; simp [h] at hq
  exact ⟨expand d hd x, (expand_mul p hp.ne' d hd x).symm⟩

end Ramification.Cusp
