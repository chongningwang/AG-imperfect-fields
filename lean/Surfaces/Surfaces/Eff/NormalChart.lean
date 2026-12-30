/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Testing integrality of fractions on principalizing charts -/

public section

open Polynomial Filter

namespace Surfaces.Eff

namespace NormalChart

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Clear the lower coefficients of a monic equation by scaling its root. -/
theorem scale_integral [Field K] [Algebra T K] (p : K[X]) (hp : p.Monic)
    {z : K} (hz : p.eval z = 0) (c : T)
    (hc : ∀ i, algebraMap T K c * p.coeff i ∈ Set.range (algebraMap T K)) :
    IsIntegral T (algebraMap T K c * z) := by
  let f := algebraMap T K
  have lifts : p.scaleRoots (f c) ∈ Polynomial.lifts f := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with lt | eq | gt
    · obtain ⟨b, hb⟩ := hc i
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt lt).ne'
      refine ⟨b * c ^ m, ?_⟩
      rw [map_mul, map_pow, hm, pow_succ', ← mul_assoc, mul_comm (p.coeff i)]
      exact congrArg (· * f c ^ m) hb
    · exact ⟨1, by simp [eq, hp.coeff_natDegree]⟩
    exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt gt]⟩
  obtain ⟨q, eq, _, mon⟩ := lifts_and_degree_eq_and_monic lifts
    ((monic_scaleRoots_iff _).mpr hp)
  refine ⟨q, mon, ?_⟩
  change q.eval₂ f (f c * z) = 0
  rw [← eval_map, eq]
  simpa only [RingHom.id_apply, eval₂_id, hz, mul_zero] using
    (scaleRoots_eval₂_mul (p := p) (RingHom.id K) z (f c))

variable [Algebra R S] {I : Ideal R} {a : R} [IsLocalization.Away a S]

theorem clear (a : R) [IsLocalization.Away a S] (z : S) :
    ∀ᶠ n : ℕ in atTop, ∃ b : R, algebraMap R S a ^ n * z = algebraMap R S b := by
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj a z
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨b * a ^ k, by rw [map_mul, map_pow, ← hb, mul_comm z, pow_add, mul_right_comm]⟩

theorem clear_chart (ha : a ∈ I) (z : S) (hz : z ∈ I.affineBlowup a S) :
    ∀ᶠ n : ℕ in atTop, ∃ b ∈ I ^ n, algebraMap R S a ^ n * z = algebraMap R S b := by
  obtain ⟨m, b, hb, eq⟩ := (Ideal.mem_affineBlowup_iff ha).mp hz
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨b * a ^ k, by rw [pow_add]; exact Ideal.mul_mem_mul hb (Ideal.pow_mem_pow ha k), ?_⟩
  rw [map_mul, map_pow, ← eq, pow_add, mul_right_comm]

/-- In a normal domain where I becomes (t), the numerator belongs to
(t^n). The same exponent works on all such charts. -/
theorem test [IsDomain T] [IsIntegrallyClosed T] (f : R →+* T) (fa : f a ≠ 0)
    (ha : a ∈ I) (pr : (I.map f).IsPrincipal) (p : S[X]) (hp : p.Monic)
    (z : S) (hz : p.eval z = 0) (n : ℕ) (b : R)
    (eq : algebraMap R S a ^ n * z = algebraMap R S b)
    (clearCoeff : ∀ i, ∃ y ∈ I ^ n, algebraMap R S a ^ n * p.coeff i = algebraMap R S y) :
    f b ∈ I.map f ^ n := by
  obtain ⟨t, ht⟩ := pr.principal
  change I.map f = Ideal.span {t} at ht
  have mem := Ideal.mem_map_of_mem f ha
  rw [ht, Ideal.mem_span_singleton] at mem
  obtain ⟨r, hr⟩ := mem
  have nt : t ≠ 0 := left_ne_zero_of_mul (hr ▸ fa : t * r ≠ 0)
  let K := FractionRing T
  let j := algebraMap T K
  have inj := IsFractionRing.injective T K
  have u : IsUnit ((j.comp f) a) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr fa)
  let g : S →+* K := IsLocalization.Away.lift a u
  have calc_eq (w : S) (y : R) (h : algebraMap R S a ^ n * w = algebraMap R S y) :
      j (t ^ n) * (j (r ^ n) * g w) = j (f y) := by
    have e := congrArg g h
    rw [map_mul, map_pow, show g (algebraMap R S a) = j (f a) from
      IsLocalization.Away.lift_eq a u a, hr, map_mul, mul_pow, mul_assoc] at e
    rw [map_pow, map_pow]
    exact e.trans (IsLocalization.Away.lift_eq a u y)
  have int : IsIntegral T (j (r ^ n) * g z) := by
    apply scale_integral (p.map g) (hp.map g) (by rw [eval_map, eval₂_at_apply, hz, map_zero])
    intro i
    obtain ⟨y, hy, he⟩ := clearCoeff i
    have mt := Ideal.mem_map_of_mem f hy
    rw [Ideal.map_pow, ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at mt
    obtain ⟨d, hd⟩ := mt
    refine ⟨d, ?_⟩
    rw [coeff_map]
    apply mul_left_cancel₀ (show j (t ^ n) ≠ 0 from
      (map_ne_zero_iff _ inj).mpr (pow_ne_zero _ nt))
    rw [calc_eq _ _ he, hd, map_mul]
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  rw [ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨d, inj ?_⟩
  rw [map_mul, hd]
  exact (calc_eq z b eq).symm

universe u

/-- A subalgebra between a domain and a normal birational overring is
normal if it contains all elements of the overring integral over it. -/
theorem intermediate [IsDomain R] [IsDomain S] [IsIntegrallyClosed S]
    (K : Type*) [Field K] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [IsFractionRing R K] [IsFractionRing S K] (D : Subalgebra R S)
    (closed : ∀ z : S, IsIntegral D z → z ∈ D) : IsIntegrallyClosed D := by
  let _ : Algebra D K := Algebra.compHom K (algebraMap D S)
  have tower := IsScalarTower.of_algebraMap_eq' (R := D) (S := S) (A := K) rfl
  have inj : Function.Injective (algebraMap D K) :=
    (IsFractionRing.injective S K).comp (show Function.Injective (algebraMap D S) from
      Subtype.val_injective)
  have faith := (faithfulSMul_iff_algebraMap_injective D K).mpr inj
  have : IsFractionRing D K := by
    apply @IsFractionRing.of_field D _ K _ _ faith
    intro x
    obtain ⟨a, b, _, eq⟩ := IsFractionRing.div_surjective R x
    refine ⟨algebraMap R D a, algebraMap R D b, ?_⟩
    rw [IsScalarTower.algebraMap_apply R S K a, IsScalarTower.algebraMap_apply R S K b] at eq
    exact eq.symm
  rw [isIntegrallyClosed_iff K]
  intro x hx
  obtain ⟨z, rfl⟩ := (isIntegrallyClosed_iff K).mp
    (inferInstance : IsIntegrallyClosed S) (@IsIntegral.tower_top D S K _ _ _ _ _ _ tower _ hx)
  have h : IsIntegral D z := RingHom.IsIntegralElem.of_map
    (g := algebraMap S K) (IsFractionRing.injective S K) hx
  exact ⟨⟨z, closed z h⟩, rfl⟩

/-- Membership in powers of I can be checked on normal domains
where I becomes principal. -/
@[expose] def DetectsPowers {A : Type u} [CommRing A] (L : Ideal A) : Prop :=
  ∀ (n : ℕ) (b : A), (∀ (B : Type u) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    (f : A →+* B), Function.Injective f → (L.map f).IsPrincipal → f b ∈ L.map f ^ n) →
    b ∈ L ^ n

theorem integral_mem (ha : a ∈ I) (na : a ≠ 0) (det : DetectsPowers I)
    (z : S) (h : IsIntegral (I.affineBlowup a S) z) : z ∈ I.affineBlowup a S := by
  obtain ⟨q, mon, zero⟩ := h
  let p := q.map (algebraMap (I.affineBlowup a S) S)
  have hp : p.Monic := mon.map _
  have hz : p.eval z = 0 := (eval_map _ _).trans zero
  have ev : ∀ᶠ n : ℕ in atTop, ∀ c ∈ Set.range p.coeff,
      ∃ y ∈ I ^ n, algebraMap R S a ^ n * c = algebraMap R S y := by
    apply (eventually_all_finite p.coeff.finite_range).mpr
    rintro _ ⟨i, rfl⟩
    apply clear_chart ha
    unfold p
    rw [coeff_map]
    exact (q.coeff i).property
  obtain ⟨n, hn, b, eq⟩ := (ev.and (clear a z)).exists
  apply (Ideal.mem_affineBlowup_iff ha).mpr
  refine ⟨n, b, det n b ?_, eq⟩
  intro T _ _ _ f hf pr
  exact test f ((map_ne_zero_iff _ hf).mpr na) ha pr p hp z hz n b eq
    (fun i ↦ hn _ (Set.mem_range_self i))

theorem normal [IsDomain R] [IsIntegrallyClosed R] (ha : a ∈ I) (na : a ≠ 0)
    (det : DetectsPowers I) : IsIntegrallyClosed (I.affineBlowup a S) := by
  have h := powers_le_nonZeroDivisors_of_noZeroDivisors na
  have := IsLocalization.Away.isDomain S na
  have := isIntegrallyClosed_of_isLocalization S _ h
  let K := FractionRing R
  let f : S →+* K := IsLocalization.map _ (T := nonZeroDivisors R) (RingHom.id R) h
  let _ := f.toAlgebra
  have tower : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsLocalization.map_eq (S := S) (Q := K) (g := RingHom.id R)
      (T := nonZeroDivisors R) h x).symm
  have := IsFractionRing.isFractionRing_of_isLocalization _ S K h
  exact intermediate K _ (integral_mem ha na det)

end NormalChart

end Surfaces.Eff
