/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourOrders
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein

/-! # Uniformizers at the ramified points -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Curves IsLocalRing Module

variable {F E : Type u} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  {S : Finset k} {z : F} (hz : z ^ 2 - z = algebraMap (RatFunc k) F (rhs S))
  (hg : adjoin (RatFunc k) {z} = ⊤)

include hz hg in
theorem pole_degree (P : Place k F) (hd : finrank (RatFunc k) F = 2)
    (hp : P.restrict k (RatFunc k) ∈ poles S) : P.degree = 1 := by
  have ht : IsTotallyRamified (RatFunc k) P := by
    rw [isTotallyRamified_iff, hd, (pole_orders hz hg P hp).2]
  have he := finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k (RatFunc k) P
  rwa [finrank_self, one_mul, relativeDegree_eq_one_of_isTotallyRamified k _ ht,
    one_mul, poles_degree hp] at he

omit [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] in
include hz in
theorem infinity_square [Field E] [CharP E 2] [Algebra F E] {y : E} {a : k} {T : Finset k}
    (hy : y ^ 2 = algebraMap F E (algebraMap (RatFunc k) F (radicand a T))) :
    ∃ x : E, algebraMap F E (z + algebraMap (RatFunc k) F (correction a S T))⁻¹ = x ^ 2 := by
  let q := algebraMap F E (algebraMap (RatFunc k) F (product T))
  have hn : q ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr
    ((map_ne_zero_iff _ (algebraMap (RatFunc k) F).injective).mpr (product_ne T))
  refine ⟨(y / q + algebraMap F E z)⁻¹, ?_⟩
  rw [map_inv₀, inv_pow, add_pow_char, div_pow, hy, ← map_pow _ z, sub_eq_iff_eq_add.mp hz]
  simp only [radicand, rhs, correction, map_add, map_mul, map_pow, map_inv₀]
  rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hn), inv_pow, div_eq_mul_inv]
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  congr 1
  ring_nf
  simp [h2, q]

variable {B : Type u} [CommRing B] [Algebra k B] [IsDomain B] [IsDiscreteValuationRing B]
  {A : Subalgebra k B} {u : B}

theorem all_of_uniformizer [FiniteDimensional k (B ⧸ A.toSubmodule)]
    (hd : finrank k (ResidueField B) = 1) (hu : Irreducible u) (hm : u ∈ A) : ∀ b, b ∈ A := by
  obtain ⟨n, hn⟩ := Normalization.exists_conductor A hu
  suffices ∀ i : ℕ, (∀ b, u ^ i * b ∈ A) → ∀ b, b ∈ A from this n hn
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    apply ih
    intro b
    obtain ⟨c, hc⟩ := residue_constant hd b
    rw [hu.maximalIdeal_eq, Ideal.mem_span_singleton] at hc
    obtain ⟨v, hv⟩ := hc
    rw [sub_eq_iff_eq_add.mp hv, mul_add, ← mul_assoc, ← pow_succ]
    exact A.add_mem (h v) (A.mul_mem (pow_mem hm _) (A.algebraMap_mem _))

theorem inverse_relation {x : F} (hx : x ≠ 0) (hr : x ^ 2 - x ≠ 0) :
    (x ^ 2 - x)⁻¹ * (1 - x⁻¹) = x⁻¹ ^ 2 := by
  apply mul_left_cancel₀ hr
  rw [mul_inv_cancel_left₀ hr]
  field_simp

omit [FiniteDimensional (RatFunc k) F] in
include hz in
theorem pole_cube [Algebra B F] [IsScalarTower k B F] [IsFractionRing B F]
    (ha : DivisionClosed A) (hs : ∀ x : B, x ^ 2 ∈ A)
    {t : B} (ht : algebraMap B F t = algebraMap (RatFunc k) F RatFunc.X)
    (hm : t ∈ A) (hu : algebraMap B F u = z⁻¹) (hn : ¬ IsUnit u)
    (h0 : z ≠ 0) (hr : z ^ 2 - z ≠ 0) : u ^ 3 ∈ A := by
  have h1 : IsUnit (1 - u) := (isUnit_or_isUnit_one_sub_self u).resolve_left hn
  obtain ⟨b, hb⟩ := (h1.dvd : 1 - u ∣ u ^ 2)
  have he : algebraMap B F b = algebraMap (RatFunc k) F (rhs S)⁻¹ := by
    apply mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective B F)).mpr h1.ne_zero)
    rw [← map_mul, ← hb, map_pow, map_sub, map_one, hu, map_inv₀, ← hz, mul_comm,
      inverse_relation h0 hr]
  have hc := contains_rational ha RatFunc.transcendental_X RatFunc.adjoin_X hm ht b _ he
  have hh : u ^ 3 = u ^ 2 - (1 - u) ^ 2 * b := by
    linear_combination -(1 - u) * hb
  rw [hh]
  exact A.sub_mem (hs _) (A.mul_mem (hs _) hc)

end Ramification.Four
