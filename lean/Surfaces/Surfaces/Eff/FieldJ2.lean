/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenericField
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Noetherian

/-! # Openness of the regular locus over an arbitrary field -/

public section

open PrimeSpectrum TauCeti.Excellence IsLocalRing

namespace Surfaces.Eff

universe u

namespace FieldJ2

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private theorem spread (P : Ideal R) [P.IsPrime] :
    ∃ a ∉ P, ∀ Q : Ideal R, ∀ [Q.IsPrime], a ∉ Q →
      (P.map (algebraMap R (Localization.AtPrime Q))).spanFinrank ≤
        (maximalIdeal (Localization.AtPrime P)).spanFinrank := by
  classical
  let A := Localization.AtPrime P
  obtain ⟨S, card, gen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal A).fg_of_isNoetherianRing
  have lift (z : S) : ∃ x : P × P.primeCompl,
      z.val * algebraMap R A x.2 = algebraMap R A x.1 := by
    apply (IsLocalization.mem_map_algebraMap_iff P.primeCompl A).mp
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal, ← gen]
    exact Ideal.subset_span z.property
  choose x hx using lift
  let t := fun z : S ↦ (x z).1.val
  let I := Ideal.span (Set.range t)
  have le : I ≤ P := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun z ↦ (x z).1.property)
  have eq : I.map (algebraMap R A) = maximalIdeal A := by
    refine le_antisymm ((Ideal.map_mono le).trans_eq
      (IsLocalization.AtPrime.map_eq_maximalIdeal P A)) ?_
    rw [← gen]
    apply Ideal.span_le.mpr
    intro z hz
    let w : S := ⟨z, hz⟩
    apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units A (x w).2)).mp
    rw [mul_comm, show z * _ = _ from hx w]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨w, rfl⟩)
  obtain ⟨T, hT⟩ := P.fg_of_isNoetherianRing
  have clearDen (z : T) : ∃ d : P.primeCompl, d.val * z.val ∈ I := by
    have m : algebraMap R A z.val ∈ I.map (algebraMap R A) := by
      rw [eq, ← IsLocalization.AtPrime.map_eq_maximalIdeal P A]
      exact Ideal.mem_map_of_mem _ (hT ▸ Ideal.subset_span z.property)
    obtain ⟨d, hd, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      P.primeCompl A I z.val).mp m
    exact ⟨⟨d, hd⟩, h⟩
  choose d hd using clearDen
  let a := ∏ z : T, d z
  refine ⟨a.val, a.property, ?_⟩
  intro Q prime avoid
  let B := Localization.AtPrime Q
  have same : P.map (algebraMap R B) = I.map (algebraMap R B) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono le)
    rw [← hT]
    apply Ideal.span_le.mpr
    intro z hz
    let w : T := ⟨z, hz⟩
    have dv : (d w).val ∣ a.val := map_dvd (P.primeCompl.subtype)
      (Finset.dvd_prod_of_mem d (Finset.mem_univ w))
    have out : (d w).val ∉ Q := fun h ↦ avoid (Q.mem_of_dvd dv h)
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl B I z).mpr
    exact ⟨_, out, hd w⟩
  rw [same]
  refine (Ideal.spanFinrank_map_le_of_fg _ I.fg_of_isNoetherianRing).trans ?_
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range t)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
  simp [Nat.card_eq_fintype_card, card, A]

omit [IsNoetherianRing R] in
private theorem generalize_regular : StableUnderGeneralization (regularLocus R) := by
  intro q p h reg
  rw [mem_regularLocus] at reg
  let A := Localization.AtPrime q.asIdeal
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso A q.asIdeal
  let y : Set.Iic q := ⟨p, (le_iff_specializes p q).mpr h⟩
  let z := e.symm y
  have eq : comap (algebraMap R A) z = p :=
    congrArg Subtype.val (e.apply_symm_apply y)
  rw [← eq]
  change z ∈ comap (algebraMap R A) ⁻¹' regularLocus R
  rw [Submonoid.preimage_comap_regularLocus q.asIdeal.primeCompl,
    regularLocus_eq_univ]
  trivial

private theorem lift_regular (P : Ideal R) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime P)]
    (p : PrimeSpectrum (R ⧸ P)) (reg : p ∈ regularLocus (R ⧸ P))
    (bound : (P.map (algebraMap R (Localization.AtPrime
      (p.asIdeal.comap (Ideal.Quotient.mk P))))).spanFinrank ≤
        (maximalIdeal (Localization.AtPrime P)).spanFinrank) :
    comap (Ideal.Quotient.mk P) p ∈ regularLocus R := by
  let Q := p.asIdeal.comap (Ideal.Quotient.mk P)
  let B := Localization.AtPrime Q
  let I := P.map (algebraMap R B)
  have loc : IsLocalization p.asIdeal.primeCompl (B ⧸ I) := by
    rw [← p.asIdeal.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ P) Q.primeCompl)
      (B ⧸ P.map (algebraMap R B)))
  have : IsRegularLocalRing (B ⧸ I) :=
    (mem_regularLocus_iff_of_isLocalization (p := p) (B ⧸ I)).mp reg
  have dis : Disjoint (Q.primeCompl : Set R) (P : Set R) := by
    refine Set.disjoint_left.mpr fun x hx h ↦ hx ?_
    exact Ideal.mem_comap.mpr ((Ideal.Quotient.eq_zero_iff_mem.mpr h).symm ▸
      p.asIdeal.zero_mem)
  have under : I.under R = P := IsLocalization.under_map_of_isPrime_disjoint
    Q.primeCompl B inferInstance dis
  rw [mem_regularLocus]
  refine I.isRegularLocalRing_of_quotient_of_spanFinrank_le bound ?_
  rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R := Localization.AtPrime P),
    IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P), add_comm]
  have height : P.height = I.height := by
    exact (congrArg Ideal.height under.symm).trans (IsLocalization.height_under Q.primeCompl I)
  rw [height]
  exact I.height_add_ringKrullDim_quotient_le

variable (k : Type u) [Field k]

theorem regular_open [Algebra k R] [Algebra.FiniteType k R] : IsOpen (regularLocus R) := by
  apply PrimeSpectrum.isOpen_of_stableUnderGeneralization_of_exists_notMem generalize_regular
  intro p reg
  rw [mem_regularLocus] at reg
  let P := p.asIdeal
  obtain ⟨a, ha, bound⟩ := spread P
  obtain ⟨U, op, mem, sub⟩ := generic_regular k (R ⧸ P)
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hb, small⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open mem op
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hc : c ∉ P := fun h ↦ hb (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  refine ⟨a * c, P.primeCompl.mul_mem ha hc, ?_⟩
  intro q le avoid
  have hq : (q.asIdeal.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]
      exact le)
  let t : PrimeSpectrum (R ⧸ P) := ⟨_, hq⟩
  have eq : comap (Ideal.Quotient.mk P) t = q := PrimeSpectrum.ext (Ideal.comap_map_mk le)
  have out : Ideal.Quotient.mk P c ∉ t.asIdeal := by
    intro m
    have h : c ∈ (comap (Ideal.Quotient.mk P) t).asIdeal := m
    rw [eq] at h
    exact avoid (q.asIdeal.mul_mem_left _ h)
  rw [← eq]
  apply lift_regular P t (sub (small out))
  apply bound
  change a ∉ (comap (Ideal.Quotient.mk P) t).asIdeal
  rw [eq]
  exact fun h ↦ avoid (q.asIdeal.mul_mem_right _ h)

/-- Every field is J-2, with no perfection or finite p-rank assumption. -/
theorem field_isJ2 : IsJ2 k where
  isNoetherianRing := inferInstance
  forall_isOpen_regularLocus B _ _ ft := by
    have := Algebra.FiniteType.isNoetherianRing k B
    exact regular_open k

end FieldJ2

end Surfaces.Eff
