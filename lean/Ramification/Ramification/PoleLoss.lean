/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.PoleConjugates
public import Curves.ArtinSchreier

/-! # Lemma 4.6(1). The local loss at an Artin–Schreier pole -/

@[expose] public section
noncomputable section

open Polynomial IsLocalRing IsDiscreteValuationRing

namespace Ramification.ArtinSchreier

variable {p n : ℕ} [Fact p.Prime]

theorem inverse_equation {E : Type*} [Field E] {z a : E}
    (ha : a ≠ 0) (hz : z ^ p - z = a⁻¹) : InverseRoot p a z⁻¹ := by
  have hp := (Fact.out : p.Prime).pos
  have hn : z ≠ 0 := by
    intro he
    rw [he, zero_pow hp.ne', sub_zero] at hz
    exact inv_ne_zero ha hz.symm
  have hm : z * (z⁻¹) ^ p = (z⁻¹) ^ (p - 1) := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hp, pow_succ]
    rw [mul_comm _ (z⁻¹), ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hh := congrArg (fun t ↦ t * (z⁻¹) ^ p) hz
  rw [sub_mul, hm, ← mul_pow, mul_inv_cancel₀ hn, one_pow] at hh
  rw [InverseRoot, hh, mul_inv_cancel_left₀ ha]

theorem inverse_integral {O E : Type*} [CommRing O] [IsDomain O] [Field E] [Algebra O E]
    {a : O} {x : E} (h : InverseRoot p (algebraMap O E a) x) : IsIntegral O x := by
  refine ⟨X ^ p - C a * (1 - X ^ (p - 1)), monic_X_pow_sub ?_, ?_⟩
  · apply degree_le_natDegree.trans_lt
    have hp := (Fact.out : p.Prime).one_lt
    have hd := (natDegree_C_mul_le a (1 - (X : O[X]) ^ (p - 1))).trans
      (natDegree_sub_le _ _)
    rw [natDegree_one, natDegree_X_pow] at hd
    exact_mod_cast hd.trans_lt (by omega : max 0 (p - 1) < p)
  · simp [show x ^ p = _ from h]

universe u

variable (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field F] [Field E]
  [Algebra O F] [IsFractionRing O F] [Algebra F E] [Algebra O E] [IsScalarTower O F E]
  [FiniteDimensional F E] [CharP O p] {a : O} {z : E}
  (ha : addVal O a = n) (hn : ¬ p ∣ n)
  (hz : z ^ p - z = algebraMap F E ((algebraMap O F a)⁻¹))

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [FiniteDimensional F E] [CharP O p] in
include ha hz in
theorem pole_inverse :
    ∃ x : integralClosure O E, InverseRoot p (algebraMap O (integralClosure O E) a) x := by
  have h0 : a ≠ 0 := mt addVal_eq_top_iff.mpr (ha ▸ ENat.natCast_ne_top n)
  rw [map_inv₀, ← IsScalarTower.algebraMap_apply] at hz
  have hi := inverse_equation (show algebraMap O E a ≠ 0 from by
    rw [IsScalarTower.algebraMap_apply O F E]
    exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr h0)) hz
  refine ⟨⟨_, inverse_integral hi⟩, ?_⟩
  unfold InverseRoot
  apply Subtype.ext
  exact hi

variable (hg : IntermediateField.adjoin F {z} = ⊤)

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [IsFractionRing O F] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E] in
include hz hg in
theorem pole_galois : IsGalois F E := by
  have : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast (algebraMap O F), CharP.cast_eq_zero O p, map_zero])
  exact TauCeti.ArtinSchreier.isGalois hz hg

include ha hn hz hg in
theorem lemmaFourSixOne (t : ℝ) :
    letI := pole_galois O F E hz hg
    Real.exp (-Dedekind.separableLoss O F E t) =
      EvenSigns.geometric p (↑(n + 1) * t) / p := by
  let := pole_galois O F E hz hg
  obtain ⟨x, hx⟩ := pole_inverse O F E ha hz
  exact inverse_loss O F E ha hn hx (Curves.ArtinSchreier.degree_le hz hg) t

end Ramification.ArtinSchreier
