/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourLoss
public import Curves.ConstantMod

/-! # Finite charts away from the simple poles -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Curves IsLocalRing Polynomial

variable {B F : Type u} [CommRing B] [Algebra k B] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [Algebra B F] [IsScalarTower k B F]
  {S T : Finset k} {t : B} (ht : algebraMap B F t = algebraMap (RatFunc k) F RatFunc.X)

def evalProduct (T : Finset k) (t : B) : B := ∏ b ∈ T, (t - algebraMap k B b)

include ht in
theorem product_map (T : Finset k) :
    algebraMap B F (evalProduct T t) = algebraMap (RatFunc k) F (product T) := by
  simp only [evalProduct, product, map_prod, map_sub, ht, ← RatFunc.algebraMap_eq_C,
    ← IsScalarTower.algebraMap_apply]

theorem product_unit (hu : ∀ b ∈ T, IsUnit (t - algebraMap k B b)) :
    IsUnit (evalProduct T t) := by
  exact IsUnit.prod_iff.mpr hu

include ht in
theorem rhs_map (hu : ∀ b ∈ S, IsUnit (t - algebraMap k B b)) :
    ∃ r : B, algebraMap B F r = algebraMap (RatFunc k) F (rhs S) := by
  have H (b : k) (hb : b ∈ S) :
      ∃ u : B, algebraMap B F u = algebraMap (RatFunc k) F (term b) := by
    obtain ⟨u, he⟩ := ((hu b hb).dvd : _ ∣ (1 : B))
    refine ⟨u, ?_⟩
    have h := congrArg (algebraMap B F) he
    rw [map_one, map_mul, map_sub, ht, ← IsScalarTower.algebraMap_apply] at h
    rw [term, map_inv₀, map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    exact eq_inv_of_mul_eq_one_right h.symm
  choose! u hu' using H
  exact ⟨t + ∑ b ∈ S, u b, by
    rw [rhs, map_add, map_add, ht, map_sum, map_sum, Finset.sum_congr rfl hu']⟩

variable [IsDomain B] [IsDiscreteValuationRing B] [IsFractionRing B F]
  {z : F} (hz : z ^ 2 - z = algebraMap (RatFunc k) F (rhs S))
  (hg : adjoin (RatFunc k) {z} = ⊤)

include ht hz in
theorem regular_artin (hu : ∀ b ∈ S, IsUnit (t - algebraMap k B b)) :
    ∃ u : B, algebraMap B F u = z := by
  obtain ⟨r, hr⟩ := rhs_map ht hu
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨X ^ 2 - (X + C r), monic_X_pow_sub ?_, ?_⟩
  · rw [degree_X_add_C]; norm_num
  · change aeval z (X ^ 2 - (X + C r)) = 0
    rw [map_sub, map_pow, map_add, aeval_X, aeval_C, hr, ← hz]; ring

include ht hz hg in
theorem finite_chart [CharP F 2] {A : Subalgebra k B} (ha : DivisionClosed A)
    (hu : ∀ b ∈ S, IsUnit (t - algebraMap k B b)) (hm : t ∈ A)
    (hs : ∀ b : B, b ^ 2 ∈ A) : ∀ b, b ∈ A := by
  have hc := contains_rational ha RatFunc.transcendental_X RatFunc.adjoin_X hm ht
  obtain ⟨u, he⟩ := regular_artin ht hz hu
  have hr := hc (u ^ 2 - u) (rhs S) (by rw [map_sub, map_pow, he, hz])
  have h : u ∈ A := by simpa using A.sub_mem (hs u) hr
  exact contains_artin ha hc h he hz hg

end Ramification.Four
