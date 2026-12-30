/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CuspDiagonal
public import Ramification.LocalFactor
public import Ramification.GeometricLog

/-! # The repeated geometric factor at a cusp -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries Finset

namespace Ramification.Cusp

theorem sum_mod {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p d : ℕ) :
    ∑ j ∈ range (p * d), f (j % p) = d • ∑ j ∈ range p, f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul]
    congr 1
    exact sum_congr rfl fun i hi ↦ by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hi)]

open Curves.Cusp Normalization

variable (k : Type*) [Field k] {B : Type*} [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra k B] [Algebra k⟦X⟧ B] [IsScalarTower k k⟦X⟧ B]
  [FiniteDimensional k (ResidueField B)]
  {u : B} {p q : ℕ} (hu : Irreducible u) (ht : algebraMap k⟦X⟧ B X = u ^ q)
  (hr : finrank k (ResidueField B) = 1) (hpq : p ∣ q) (hq : 0 < q)

def algebra (k : Type*) [Field k] {B : Type*} [CommRing B] [Algebra k B]
    [Algebra k⟦X⟧ B] [IsScalarTower k k⟦X⟧ B] (u : B) (p q : ℕ) : Subalgebra k B :=
  (ring k⟦X⟧ u p q).restrictScalars k

def parameter (p : ℕ) : Parameter (algebra k u p q) q :=
  ⟨u, hu, hq, by rw [← ht]; exact (ring k⟦X⟧ u p q).algebraMap_mem _,
    IsScalarTower.toAlgHom k k⟦X⟧ B, ht⟩

include hu ht hr hpq hq

theorem finite_algebra : Module.Finite k (B ⧸ (algebra k u p q).toSubmodule) :=
  finite k hu ht hr hpq hq

theorem polynomial :
    letI := finite_algebra k hu ht hr hpq hq
    (parameter k hu ht hq p).polynomial =
      ∑ i ∈ range q, Polynomial.X ^ (i % p) := by
  let := finite_algebra k hu ht hr hpq hq
  let r := parameter k hu ht hq p
  let := r.algebra
  have := r.tower
  have := r.finite
  have := r.free_rank.1
  have he : r.lattice = ring k⟦X⟧ u p q := by ext; rfl
  obtain ⟨s⟩ := diagonal k hu (show algebraMap k⟦X⟧ B X = u ^ q from ht) hr hpq hq
  change DVR.hilbertPolynomial r.lattice.toSubmodule = _
  rw [he]
  rw [DVR.hilbertPolynomial_smith s.smith, s.exponent_smith]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.X ^ (i % p)) _

theorem polynomial_eval (t : ℝ) :
    letI := finite_algebra k hu ht hr hpq hq
    (parameter k hu ht hq p).polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-t)) =
      (q / p : ℕ) * EvenSigns.geometric p t := by
  let := finite_algebra k hu ht hr hpq hq
  rw [polynomial k hu ht hr hpq hq, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_X_pow]
  have he := sum_mod (fun i ↦ Real.exp (-t) ^ i) p (q / p)
  rw [Nat.mul_div_cancel' hpq, nsmul_eq_mul] at he
  exact he

end Ramification.Cusp
