/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GlobalPolynomial
public import Ramification.TameRecovery

/-! # Nonvanishing at zero for the polynomial of a reduced twist -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Normalization.Parameter

open PowerSeries

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] {A : Subalgebra k B} {q : ℕ} [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] (r : Parameter A q)

theorem polynomial_constant : 0 < r.polynomial.coeff 0 := by
  let _ := r.algebra
  have := r.finite
  obtain ⟨_, _, hr, hs⟩ := r.free_rank
  obtain ⟨a, _, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted r.lattice.toSubmodule (hs.trans hr.symm)
  obtain ⟨i, hi⟩ := s.exists_zero irreducible_X r.not_unit
  change 0 < DVR.multiplicity r.lattice.toSubmodule 0
  rw [DVR.multiplicity_eq_count s.smith, DVR.Diagonal.exponent_smith]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem factor_constant : (smithFactor r.polynomial).coeff 0 ≠ 0 := by
  rw [smithFactor_coeff, r.polynomial_one]
  have h := r.polynomial_constant
  have := r.hq
  have := finrank_pos (R := k) (M := ResidueField B)
  positivity

end Ramification.Normalization.Parameter

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

theorem localSmith_constant (x : closedPoints V) :
    (smithFactor (localSmith k ν q hi hq hp x)).coeff 0 ≠ 0 := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_irreducible (completedStalk x.val)
  let H := completed_powers ν q k hi hp x
  let r := Normalization.Parameter.ofUniformizer hq H z hz
  have hl : normalizationLocalLoss ν q k hi hq hp x = r.loss := Normalization.loss_eq hq H r
  have he : smithFactor (localSmith k ν q hi hq hp x) = smithFactor r.polynomial := by
    apply atExp_injective
    funext t
    have ht := localSmith_loss k ν q hi hq hp x (t / q)
    rw [hl, ← r.factor_loss, mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)] at ht
    exact ht
  rw [he]
  exact r.factor_constant

theorem normalizationPolynomial_constant :
    (normalizationPolynomial k ν q hi hq hp).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, normalizationPolynomial, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro x _
  rw [eval_pow, ← coeff_zero_eq_eval_zero]
  exact pow_ne_zero _ (localSmith_constant k ν q hi hq hp x)

theorem normalization_linear :
    LinearPolynomial (normalizationLoss ν q k hi hq hp) 0
      (expand ℚ q (normalizationPolynomial k ν q hi hq hp)) := by
  refine ⟨by rw [Tame.expand_constant hq]; exact normalizationPolynomial_constant k ν q hi hq hp,
    fun t ↦ ?_⟩
  rw [atExp_expand, normalizationPolynomial_loss, zero_mul, zero_sub]

end Ramification.Curve
