/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CuspDelta

/-! # Recognition of the cusp by two powers and the colength -/

@[expose] public section
noncomputable section

open PowerSeries Module IsLocalRing

namespace Ramification.Cusp

open Normalization

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

theorem eq_of_colength {A C : Subalgebra k B} [FiniteDimensional k (B ⧸ A.toSubmodule)]
    [FiniteDimensional k (B ⧸ C.toSubmodule)] (hle : C ≤ A)
    (he : finrank k (B ⧸ C.toSubmodule) = finrank k (B ⧸ A.toSubmodule)) : A = C := by
  have h : C.toSubmodule ≤ A.toSubmodule := hle
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr
    (Submodule.factor_surjective h)
  apply le_antisymm _ hle
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero C.toSubmodule).mp
  apply hi
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero A.toSubmodule).mpr hx

variable [IsDomain B] [IsDiscreteValuationRing B] [FiniteDimensional k (ResidueField B)]
  {p e : ℕ} [Fact p.Prime] [CharP k p] {u : B} (hu : Irreducible u)
  (hr : finrank k (ResidueField B) = 1) (he : 0 < e)

section

variable [Algebra k⟦X⟧ B] [IsScalarTower k k⟦X⟧ B]
  (ht : algebraMap k⟦X⟧ B X = u ^ p ^ e)

include hu hr ht he

theorem parameter_loss :
    letI := finite_algebra k hu ht hr (dvd_pow_self p he.ne') (pow_pos (Fact.out : p.Prime).pos e)
    (parameter k hu ht (pow_pos (Fact.out : p.Prime).pos e) p).loss = cuspLoss k p he := by
  let := finite_algebra k hu ht hr (dvd_pow_self p he.ne') (pow_pos (Fact.out : p.Prime).pos e)
  funext t
  apply neg_injective
  apply Real.exp_injective
  rw [factor k hu ht hr (dvd_pow_self p he.ne') (pow_pos (Fact.out : p.Prime).pos e), cusp_factor]

theorem parameter_delta :
    2 * finrank k (B ⧸ (algebra k u p (p ^ e)).toSubmodule) = p ^ e * (p - 1) := by
  have hq := pow_pos (Fact.out : p.Prime).pos e
  let := finite_algebra k hu ht hr (dvd_pow_self p he.ne') hq
  let := (lemmaFourSixTwo k (p := p) he).choose
  have hd := (parameter k hu ht hq p).hasDerivAt_loss.deriv
  rw [parameter_loss hu hr he ht, hr, Nat.cast_one, div_one] at hd
  have : Module.Finite k (ResidueField k⟦X⟧) :=
    Module.finite_of_finrank_pos (by rw [residue_degree_one]; exact one_pos)
  have hc := (Normalization.hasDerivAt_loss hq (powers k he)).deriv
  rw [residue_degree_one, Nat.cast_one, div_one] at hc
  have hh := hd.symm.trans hc
  exact (congrArg (2 * ·) (Nat.cast_injective (R := ℝ) hh)).trans (delta k he)

theorem recognize {A : Subalgebra k B} [FiniteDimensional k (B ⧸ A.toSubmodule)]
    (hp : u ^ p ∈ A) (hs : u ^ (p ^ e + 1) ∈ A)
    (hd : 2 * finrank k (B ⧸ A.toSubmodule) = p ^ e * (p - 1)) :
    A = algebra k u p (p ^ e) := by
  have hq := pow_pos (Fact.out : p.Prime).pos e
  have hm : u ^ p ^ e ∈ A := by
    obtain ⟨d, hd'⟩ := dvd_pow_self p he.ne'
    rw [hd', pow_mul]
    exact pow_mem hp _
  let := finite_algebra k hu ht hr (dvd_pow_self p he.ne') hq
  apply eq_of_colength _ (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((parameter_delta hu hr he ht).trans hd.symm))
  intro b hb
  change b ∈ Algebra.adjoin k⟦X⟧ {u ^ p, u ^ (p ^ e + 1)} at hb
  induction hb using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | h
    · exact hp
    · exact Set.singleton_subset_iff.mpr hs h
  | algebraMap a => exact parameter_mem A hu hq hm (IsScalarTower.toAlgHom k k⟦X⟧ B) ht a
  | add _ _ _ _ ha hb => exact A.add_mem ha hb
  | mul _ _ _ _ ha hb => exact A.mul_mem ha hb

end

include hu hr he in
theorem recognized_loss [IsAdicComplete (maximalIdeal B) B] {A : Subalgebra k B}
    [FiniteDimensional k (B ⧸ A.toSubmodule)] (hp : u ^ p ∈ A) (hs : u ^ (p ^ e + 1) ∈ A)
    (hd : 2 * finrank k (B ⧸ A.toSubmodule) = p ^ e * (p - 1))
    (ha : ∀ b : B, b ^ p ^ e ∈ A) :
    Normalization.loss (pow_pos (Fact.out : p.Prime).pos e) ha = cuspLoss k p he := by
  have hq := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨v, hv⟩ := exists_parameter k (show u ^ p ^ e ∈ maximalIdeal B from
    Ideal.pow_mem_of_mem _ hu.not_isUnit _ hq)
  let _ := v.toRingHom.toAlgebra
  have : IsScalarTower k k⟦X⟧ B := .of_algebraMap_eq fun a ↦ (v.commutes a).symm
  have ht : algebraMap k⟦X⟧ B X = u ^ p ^ e := hv
  have h := recognize hu hr he ht hp hs hd
  subst A
  exact (Normalization.loss_eq hq ha (parameter k hu ht hq p)).trans (parameter_loss hu hr he ht)

end Ramification.Cusp
