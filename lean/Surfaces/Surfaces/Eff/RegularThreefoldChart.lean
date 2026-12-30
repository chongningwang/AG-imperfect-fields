/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExceptionalPlane
public import Surfaces.Eff.LocalStrictTransform
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.KrullDimension.FiniteType
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-! # Regular threefold charts at closed points of the exceptional plane -/

public section

open IsLocalRing TauCeti.IsRegularLocalRing

namespace Surfaces.Eff

universe u

namespace DoublePoint

open QuadraticTransform

variable {R : Type u} [CommRing R]

/-- Complete a specified denominator to three regular parameters. -/
theorem complete_parameters [IsRegularLocalRing R] (dim : ringKrullDim R = 3)
    {x : R} (hx : x ∈ maximalIdeal R) (param : x ∉ maximalIdeal R ^ 2) :
    ∃ y z : R, Ideal.span {x, y, z} = maximalIdeal R := by
  let I := Ideal.span {x}
  let q := Ideal.Quotient.mk I
  have nz : x ≠ 0 := fun h ↦ param (h.symm ▸ zero_mem _)
  have : IsRegularLocalRing (R ⧸ I) := quotient_span_singleton hx param
  have two : ringKrullDim (R ⧸ I) = 2 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at dim
    have three : (maximalIdeal R).spanFinrank = 3 := by exact_mod_cast dim
    have d := spanFinrank_maximalIdeal_quotient_span_singleton_add_one nz
    have t : (maximalIdeal (R ⧸ I)).spanFinrank = 2 := Nat.succ.inj (d.trans three)
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, t]
    norm_num
  obtain ⟨a, b, h⟩ := exists_span_pair_eq_maximalIdeal two
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
  have eq : (Ideal.span {y,z}).map q = (maximalIdeal R).map q := by
    rw [Ideal.map_span, Set.image_pair,
      map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective]
    exact h
  have c := congrArg (Ideal.comap q) eq
  rw [Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,
    show RingHom.ker q = I from Ideal.mk_ker,
    sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)] at c
  exact ⟨y, z, by rw [Ideal.span_insert, sup_comm]; exact c⟩

private theorem regular_over_plane [IsNoetherianRing R]
    {F : Type u} [Field F] {x : R} (reg : x ∈ nonZeroDivisors R)
    (e : (R ⧸ Ideal.span {x}) ≃+* MvPolynomial (Fin 2) F)
    (P : Ideal R) [P.IsMaximal] (mem : x ∈ P) :
    IsRegularLocalRing (Localization.AtPrime P) ∧ ringKrullDim (Localization.AtPrime P) = 3 ∧
      algebraMap R (Localization.AtPrime P) x ∉ maximalIdeal (Localization.AtPrime P) ^ 2 := by
  let g := e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {x}))
  have sur : Function.Surjective g := e.surjective.comp Ideal.Quotient.mk_surjective
  have ker : RingHom.ker g = Ideal.span {x} := by
    ext a
    rw [RingHom.mem_ker]
    change e (Ideal.Quotient.mk _ a) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have le : RingHom.ker g ≤ P := ker.symm ▸ (Ideal.span_singleton_le_iff_mem _).mpr mem
  have mx := Ideal.IsMaximal.map_of_surjective_of_ker_le sur le
  let Q : PrimeSpectrum (MvPolynomial (Fin 2) F) := ⟨P.map g, inferInstance⟩
  have eq : Q.asIdeal.comap g = P :=
    (Ideal.comap_map_of_surjective' g sur P).trans (sup_eq_left.mpr le)
  have loc (J : Ideal R) [J.IsPrime] (hj : Q.asIdeal.comap g = J) :
      Nonempty ((Localization.AtPrime J ⧸ Ideal.span {algebraMap R (Localization.AtPrime J) x}) ≃+*
        Localization.AtPrime Q.asIdeal) := by
    subst J
    obtain ⟨d, _⟩ := local_quotient g sur ker Q
    exact ⟨d⟩
  obtain ⟨d⟩ := loc P eq
  let B := Localization.AtPrime P
  let t := algebraMap R B x
  have r : t ∈ nonZeroDivisors B :=
    IsLocalization.map_nonZeroDivisors_le P.primeCompl B ⟨x, reg, rfl⟩
  have hm : t ∈ maximalIdeal B := (IsLocalization.AtPrime.to_map_mem_maximal_iff B P x).mpr mem
  have qr : IsRegularLocalRing (B ⧸ Ideal.span {t}) := .of_ringEquiv d.symm
  have br := of_quotient_nonZeroDivisor B hm r
  have : Q.asIdeal.IsMaximal := mx
  refine ⟨br, ?_, (quotient_span_singleton_iff hm (nonZeroDivisors.ne_zero r)).mp qr⟩
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors r hm,
    ringKrullDim_eq_of_ringEquiv d, IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal,
    TauCeti.height_eq_ringKrullDim_of_isMaximal F Q.asIdeal,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  norm_num [ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card]

/-- At each closed point of the exceptional plane the ambient chart is
regular of dimension three, and the original denominator is still a parameter. -/
theorem regular_chart [IsRegularLocalRing R] (dim : ringKrullDim R = 3)
    {x : R} (hx : x ∈ maximalIdeal R) (param : x ∉ maximalIdeal R ^ 2)
    (P : PrimeSpectrum (Chart x)) (mx : P.asIdeal.IsMaximal)
    (mem : algebraMap R (Chart x) x ∈ P.asIdeal) :
    let B := Localization.AtPrime P.asIdeal
    let i := (algebraMap (Chart x) B).comp (algebraMap R (Chart x))
    IsRegularLocalRing B ∧ ringKrullDim B = 3 ∧
      i x ∈ maximalIdeal B ∧ i x ∉ maximalIdeal B ^ 2 := by
  classical
  intro B i
  obtain ⟨y, z, gen⟩ := complete_parameters dim hx param
  obtain ⟨u, v, _, _, mono⟩ := chart_ratios gen
  have : Algebra.FiniteType R (Chart x) := ⟨⟨{u, v}, by simpa using mono⟩⟩
  have := Algebra.FiniteType.isNoetherianRing R (Chart x)
  obtain ⟨e, _⟩ := exceptional_plane dim gen (fun h ↦ param (h.symm ▸ zero_mem _))
  have reg := Ideal.isRegular_algebraMap_affineBlowup (I := maximalIdeal R)
    (a := x) (S := Localization.Away x)
  obtain ⟨r, d, a⟩ := regular_over_plane reg.mem_nonZeroDivisors e P.asIdeal mem
  exact ⟨r, d, (IsLocalization.AtPrime.to_map_mem_maximal_iff B P.asIdeal _).mpr mem, a⟩

/-- The reduction of the strict transform of an order-two equation is the
nonzero polynomial obtained by dehomogenizing the quadratic initial form. -/
theorem exceptional_quadratic [IsRegularLocalRing R] (dim : ringKrullDim R = 3)
    {x y z f : R} (gen : Ideal.span {x, y, z} = maximalIdeal R)
    (param : x ∉ maximalIdeal R ^ 2)
    (sq : f ∈ maximalIdeal R ^ 2) (quad : f ∉ maximalIdeal R ^ 3) :
    let i := algebraMap R (Chart x)
    let J := Ideal.span {i x}
    let q := dehomogenize dim gen (Ideal.AssociatedGraded.mk (maximalIdeal R) 2 ⟨f, sq⟩)
    q ≠ 0 ∧ ∃ e : (Chart x ⧸ J) ≃+* Plane R,
      ∀ t, i f = i x ^ 2 * t → e (Ideal.Quotient.mk J t) = q := by
  intro i J q
  have hx : x ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  obtain ⟨e, _, _, _, h⟩ := exceptional_plane dim gen (fun h ↦ param (h.symm ▸ zero_mem _))
  refine ⟨?_, e, h 2 ⟨f, sq⟩⟩
  obtain ⟨t, eq⟩ := chart_equation hx sq
  intro zero
  apply transform_not_divisible hx param sq quad eq
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (e.injective (((h 2 ⟨f, sq⟩ t eq).trans zero).trans (map_zero e).symm))

end DoublePoint

open DoublePoint QuadraticTransform

/-- One singular step preserves a quadratic presentation in a regular
threefold. The denominator remains available as a parameter at the child. -/
theorem DoublePointStep.regular_transform {k : Type u} [Field k] [Infinite k]
    {A B : StalkClass.{u}} (step : DoublePointStep k B A)
    {S : Type u} [CommRing S] [IsRegularLocalRing S] {f : S}
    (dim : ringKrullDim S = 3) (parent : A = Quot.mk _ (.of (Hypersurface f))) :
    ∃ x ∈ maximalIdeal S, x ∉ maximalIdeal S ^ 2 ∧
      ∃ Q : PrimeSpectrum (Chart x), Q.asIdeal.IsMaximal ∧
        algebraMap S (Chart x) x ∈ Q.asIdeal ∧
        let T := Localization.AtPrime Q.asIdeal
        let i := (algebraMap (Chart x) T).comp (algebraMap S (Chart x))
        IsRegularLocalRing T ∧ ringKrullDim T = 3 ∧
        i x ∈ maximalIdeal T ∧ i x ∉ maximalIdeal T ^ 2 ∧
        ∃ t : T, i f = i x ^ 2 * t ∧ t ∈ maximalIdeal T ^ 2 ∧ t ∉ maximalIdeal T ^ 3 ∧
          B = Quot.mk _ (.of (Hypersurface t)) := by
  obtain ⟨sq, quad⟩ := step.parent_order dim parent
  obtain ⟨x, hx, param, Q, mx, mem, t, eq, child⟩ := step.strict_transform sq quad parent
  obtain ⟨reg, three, h, p⟩ := DoublePoint.regular_chart dim hx param Q mx mem
  obtain ⟨sq', quad'⟩ := step.child_order three child
  exact ⟨x, hx, param, Q, mx, mem, reg, three, h, p, t, eq, sq', quad', child⟩

end Surfaces.Eff
