/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourUniformizer
public import Curves.PowerImage

/-! # The square image at finite marked points -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Curves IsLocalRing Module

variable {B F E : Type u} [CommRing B] [Algebra k B] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [Algebra B F] [IsScalarTower k B F] [IsDomain B] [IsDiscreteValuationRing B] [IsFractionRing B F]
  [Field E] [Algebra F E] {a b : k} {T : Finset k} {t : B}
  (ht : algebraMap B F t = algebraMap (RatFunc k) F RatFunc.X)
  {y : E} (hy : y ^ 2 = algebraMap F E (algebraMap (RatFunc k) F (radicand a T)))
  {A : Subalgebra k B} (hi : PowerImage F E 2 A)

omit [IsDomain B] [IsDiscreteValuationRing B] [IsFractionRing B F] in
include ht hy in
theorem local_radicand :
    y ^ 2 = algebraMap F E (algebraMap B F (algebraMap k B a + t * evalProduct T t ^ 2)) := by
  rw [hy, radicand, ← RatFunc.algebraMap_eq_C]
  congr 1
  simp only [map_add, map_mul, map_pow, product_map ht, ht, ← IsScalarTower.algebraMap_apply]

omit [IsDomain B] [IsDiscreteValuationRing B] [IsFractionRing B F] in
include ht hy hi in
theorem local_product : t * evalProduct T t ^ 2 ∈ A := by
  simpa using A.sub_mem (hi.mem (local_radicand ht hy).symm) (A.algebraMap_mem a)

variable [CharP B 2] [CharP E 2] (hgen : adjoin F {y} = ⊤)
  (hr : finrank k (ResidueField B) = 1)
  (hc : ∀ d : k, d ^ 2 + (a + b * evalProduct T b ^ 2) ≠ 0)

omit [CharP B 2] in
theorem product_constant (t : B) (b : k)
    (hb : t - algebraMap k B b ∈ maximalIdeal B) :
    evalProduct T t - algebraMap k B (evalProduct T b) ∈ maximalIdeal B := by
  apply Ideal.Quotient.eq.mp
  have h := Ideal.Quotient.eq.mpr hb
  simp only [evalProduct, map_prod, map_sub, h, Algebra.algebraMap_self_apply]

include ht hy hi hgen hr hc in
theorem missing_parameter (hb : t - algebraMap k B b ∈ maximalIdeal B ^ 2) :
    ¬ ∀ x, x ∈ A := by
  let I := maximalIdeal B ^ 2
  have hl : I ≤ maximalIdeal B := Ideal.pow_le_self (by decide)
  have h₁ := (mem_constantMod k I).mpr ⟨b, hb⟩
  have h₂ := square_constant hr (evalProduct T t)
  have h₃ := (constantMod k I).add_mem ((constantMod k I).algebraMap_mem a)
    ((constantMod k I).mul_mem h₁ h₂)
  have hn : algebraMap k B a + t * evalProduct T t ^ 2 -
      algebraMap k B (a + b * evalProduct T b ^ 2) ∈ maximalIdeal B := by
    apply Ideal.Quotient.eq.mp
    rw [map_add, map_mul, map_add, map_mul, map_pow, map_add, map_mul, map_pow,
      Ideal.Quotient.eq.mpr (hl hb),
      Ideal.Quotient.eq.mpr (product_constant t b (hl hb) (T := T)), map_pow]
  have h := hi.constant_square rfl hr h₃ (residue_nonsquare hr hc hn)
    (local_radicand ht hy) hgen
  exact fun hall ↦ constant_proper k fun x ↦ h (hall x)

include ht hy hi hgen hr hc in
theorem missing_split (hb : b ∈ T) (hn : ¬ IsUnit (t - algebraMap k B b)) :
    ¬ ∀ x, x ∈ A := by
  have hm := product_at hb t
  have hl : Ideal.span {t - algebraMap k B b} ≤ maximalIdeal B :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn)
  have hm' := Ideal.pow_right_mono hl 2 hm
  have h₁ := (constantMod k (maximalIdeal B ^ 2)).add_mem
    ((constantMod k (maximalIdeal B ^ 2)).algebraMap_mem a) (constantMod_mem k _ hm')
  have he : evalProduct T b = 0 :=
    Finset.prod_eq_zero hb (by simp)
  rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hc
  have h₂ : algebraMap k B a + t * evalProduct T t ^ 2 - algebraMap k B a ∈ maximalIdeal B := by
    rw [add_sub_cancel_left]
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) hm'
  have h := hi.constant_square rfl hr h₁ (residue_nonsquare hr hc h₂)
    (local_radicand ht hy) hgen
  exact fun hall ↦ constant_proper k fun x ↦ h (hall x)

end Ramification.Four
