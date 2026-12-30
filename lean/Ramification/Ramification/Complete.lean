/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.Quotient

/-! # Integral closure of a complete DVR in a finite separable extension -/

@[expose] public section
noncomputable section

open AdicCompletion IsLocalRing Polynomial

namespace Ramification.Dedekind

universe u

/-- Completion of a finite module is scalar extension to the completed base. -/
theorem complete_finite (O S : Type u) [CommRing O] [CommRing S] [Algebra O S]
    [IsNoetherianRing O] [Module.Finite O S] (I : Ideal O) [IsAdicComplete I O] :
    IsAdicComplete (I.map (algebraMap O S)) S := by
  rw [IsAdicComplete.map_algebraMap_iff, ← of_bijective_iff]
  let e := ((TensorProduct.lid O S).symm.trans
    (TensorProduct.congr (ofLinearEquiv I O) (LinearEquiv.refl O S))).trans
      ((ofTensorProductEquivOfFiniteNoetherian I S).restrictScalars O)
  have he : of I S = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply (ofTensorProductEquivOfFiniteNoetherian I S).symm.injective
    rw [ofTensorProductEquivOfFiniteNoetherian_symm_of]
    have h1 : of I O 1 = 1 := rfl
    simp [e, ofLinearEquiv, h1]
  rw [he]
  exact e.bijective

private theorem trivial_idempotents {S : Type*} [CommRing S] [IsDomain S]
    (I : Ideal S) [HenselianRing S I] (x : S ⧸ I) (hx : x * x = x) : x = 0 ∨ x = 1 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  let f : S[X] := X ^ 2 - X
  have hf : f.eval y ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [f, pow_two, hx]
  have hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval y)) := by
    simp only [derivative_pow, Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one,
      pow_one, derivative_X, mul_one, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one,
      map_sub, map_mul, map_one, f]
    apply IsUnit.of_mul_eq_one (2 * Ideal.Quotient.mk I y - 1)
    linear_combination 4 * hx
  have hmon : f.Monic := monic_X_pow_sub (by rw [degree_X]; norm_num)
  obtain ⟨z, hz, hzy⟩ := HenselianRing.is_henselian f hmon y hf hu
  have h : z * (z - 1) = 0 := by simpa [IsRoot.def, f, mul_sub, pow_two] using hz
  rw [← Ideal.Quotient.eq.mpr hzy]
  rcases mul_eq_zero.mp h with h | h
  · simp [h]
  simp [sub_eq_zero.mp h]

private theorem local_of_complete {S : Type*} [CommRing S] [IsDomain S]
    (I : Ideal S) [IsAdicComplete I S] [IsArtinianRing (S ⧸ I)] : IsLocalRing S := by
  let := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson I)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  let x := Ideal.Quotient.mk I a
  obtain ⟨n, hn⟩ := IsArtinian.range_smul_pow_stabilizes (S ⧸ I) x
  let k := n + 1
  have hm : x ^ k ∈ LinearMap.range (x ^ (k + k) • LinearMap.id (R := S ⧸ I) (M := S ⧸ I)) := by
    rw [← hn _ (by omega), hn k (by omega)]
    exact ⟨1, by simp⟩
  obtain ⟨y, hy⟩ := hm
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, pow_add, mul_assoc] at hy
  have hi : x ^ k * y * (x ^ k * y) = x ^ k * y := by
    calc
      _ = x ^ k * (x ^ k * y) * y := by ring
      _ = _ := by rw [hy]
  rcases trivial_idempotents I _ hi with h | h
  · right
    apply isUnit_of_map_unit (Ideal.Quotient.mk I)
    rw [map_sub, map_one]
    exact IsNilpotent.isUnit_one_sub ⟨k, by rw [← hy, h, mul_zero]⟩
  left
  apply isUnit_of_map_unit (Ideal.Quotient.mk I)
  apply IsUnit.of_mul_eq_one (x ^ n * y)
  rw [← mul_assoc, ← pow_succ']
  exact h

/-- A finite domain over a complete local Noetherian ring has just one maximal ideal. -/
theorem finite_local (O S : Type u) [CommRing O] [CommRing S] [Algebra O S]
    [IsLocalRing O] [IsNoetherianRing O] [IsDomain S] [Module.Finite O S]
    [IsAdicComplete (maximalIdeal O) O] : IsLocalRing S := by
  let I := (maximalIdeal O).map (algebraMap O S)
  let : IsAdicComplete I S := complete_finite O S _
  let : IsArtinianRing (S ⧸ I) := by
    let := Ideal.Quotient.field (maximalIdeal O)
    let := Module.Finite.of_restrictScalars_finite O (O ⧸ maximalIdeal O) (S ⧸ I)
    exact IsArtinianRing.of_finite (O ⧸ maximalIdeal O) _
  exact local_of_complete I

theorem integralClosure_dvr (O : Type u) (F : Type*) (L : Type u)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Field F] [Field L] [Algebra O F] [IsFractionRing O F] [Algebra F L] [Algebra O L]
    [IsScalarTower O F L] [FiniteDimensional F L] [Algebra.IsSeparable F L] :
    IsDiscreteValuationRing (integralClosure O L) := by
  let := IsIntegralClosure.finite O F L (integralClosure O L)
  let := integralClosure.isDedekindDomain O F L
  let := finite_local O (integralClosure O L)
  have hn : ¬ IsField (integralClosure O L) := by
    intro h
    apply IsDiscreteValuationRing.not_isField O
    apply isField_of_isIntegral_of_isField _ h
    intro a b he
    apply IsFractionRing.injective O F
    apply (algebraMap F L).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg (fun x : integralClosure O L ↦ (x : L)) he
  exact ((IsDiscreteValuationRing.TFAE _ hn).out 3 1).mp
    (inferInstance : IsDedekindDomain (integralClosure O L))

end Ramification.Dedekind
