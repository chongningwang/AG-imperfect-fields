/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchDifferentials
import TauCeti.RingTheory.Kaehler.Conormal
import TauCeti.RingTheory.Smooth.Field
public import TauCeti.FieldTheory.Frobenius.Range
import Mathlib.RingTheory.Unramified.Field
import all Surfaces.Geonormal.BranchValuation
public import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.Normal
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing

/-! # The conormal bound at the formal curve prime -/

public section
open IsLocalRing KaehlerDifferential TensorProduct Submodule.IsPrincipal
namespace Surfaces.Geonormal.Taylor

universe u
variable {K A L : Type u} [Field K] [PerfectField K] [CommRing A] [Field L]
  [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]

omit [PerfectField K] in
/-- A nonzero residue differential leaves at most one dimension for
the kernel of the differential map. -/
theorem differential_kernel_principal
    (onto : Function.Surjective (algebraMap A L))
    (bound : Module.rank L (L ⊗[A] KaehlerDifferential K A) ≤ 2)
    (nz : Nontrivial (KaehlerDifferential K L)) :
    (LinearMap.ker (mapBaseChange K A L)).IsPrincipal := by
  let f := mapBaseChange K A L
  have h : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr
    (mapBaseChange_surjective K A L onto)
  rw [← f.rank_range_add_rank_ker, h, rank_top] at bound
  have : Module.Free L (LinearMap.ker f) := Module.Free.of_divisionRing L (LinearMap.ker f)
  apply (LinearMap.ker f).rank_le_one_iff_isPrincipal.mp
  by_contra! bad
  have pos : 1 ≤ Module.rank L (KaehlerDifferential K L) :=
    Cardinal.one_le_iff_pos.mpr (rank_pos_iff_nontrivial.mpr nz)
  have h' := (add_le_add pos (Cardinal.two_le_iff_one_lt.mpr bad)).trans bound
  norm_num at h'

/-- Formal smoothness gives injectivity of the conormal map. Since the
residue map is onto, a generator of its image lifts to a cotangent generator. -/
theorem cotangent_cyclic
    (onto : Function.Surjective (algebraMap A L))
    (bound : Module.rank L (L ⊗[A] KaehlerDifferential K A) ≤ 2)
    (nz : Nontrivial (KaehlerDifferential K L)) :
    ∃ z : (RingHom.ker (algebraMap A L)).Cotangent, ∀ w, ∃ a : A, a • z = w := by
  let f := mapBaseChange K A L
  let g := kerCotangentToTensor K A L
  have inj := kerCotangentToTensor_injective_of_formallySmooth (R := K) onto
  have := differential_kernel_principal onto bound nz
  have eq : LinearMap.range g = (LinearMap.ker f).restrictScalars A :=
    range_kerCotangentToTensor K A L onto
  obtain ⟨z, hz⟩ : generator (LinearMap.ker f) ∈ LinearMap.range g := by
    rw [eq]
    exact generator_mem (LinearMap.ker f)
  refine ⟨z, fun w ↦ ?_⟩
  have hw : g w ∈ LinearMap.ker f := by
    change g w ∈ (LinearMap.ker f).restrictScalars A
    rw [← eq]
    exact LinearMap.mem_range_self _ _
  rw [← span_singleton_generator (LinearMap.ker f)] at hw
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨a, rfl⟩ := onto c
  refine ⟨a, inj ?_⟩
  change g (a • z) = g w
  rw [map_smul, hz, ← algebraMap_smul L]
  exact hc

/-- Nakayama lifts the cotangent generator to the maximal ideal. -/
theorem principal_of_differential_bound [IsLocalRing A] [IsNoetherianRing A]
    (onto : Function.Surjective (algebraMap A L))
    (bound : Module.rank L (L ⊗[A] KaehlerDifferential K A) ≤ 2)
    (nz : Nontrivial (KaehlerDifferential K L)) :
    (maximalIdeal A).IsPrincipal := by
  have h := cotangent_cyclic onto bound nz
  have eq : RingHom.ker (algebraMap A L) = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ onto)
  rw [eq] at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
  have span : Submodule.span A {x} = ⊤ := by
    apply CotangentSpace.map_eq_top_iff.mp
    rw [Submodule.map_span, Set.image_singleton]
    exact eq_top_iff.mpr (fun w _ ↦ Submodule.mem_span_singleton.mpr (hz w))
  have e := congrArg (Submodule.map (maximalIdeal A).subtype) span
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_top, Submodule.range_subtype] at e
  exact ⟨⟨x.val, e.symm⟩⟩

open TauCeti
variable {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra B L] [IsFractionRing B L] {p : ℕ} [Fact p.Prime]

/-- An irreducible element of a DVR cannot acquire a p-th root in its fraction field. -/
theorem uniformizer_not_power (p : ℕ) [Fact p.Prime] {t : B} (ht : Irreducible t)
    (x : L) : x ^ p ≠ algebraMap B L t := by
  intro h
  have hp := (Fact.out : p.Prime).two_le
  have hi : IsIntegral B x := IsIntegral.of_pow (n := p) (by omega)
    (h.symm ▸ isIntegral_algebraMap (x := t))
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have eq : t = y ^ p := IsFractionRing.injective B L (by rw [map_pow, h])
  have hy : y ∈ maximalIdeal B := fun u ↦ ht.not_isUnit (eq.symm ▸ u.pow p)
  have e : t = y * y ^ (p - 1) := by rw [eq, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact (ht.isUnit_or_isUnit e).elim hy (Ideal.pow_mem_of_mem _ hy _ (by omega))

/-- Over its p-th powers the fraction field of a complete DVR with perfect
residue field is generated by a single uniformizer. -/
theorem dvr_frobenius_generator (K : Type u) [Field K] [PerfectField K] [Algebra K L]
    [CharP K p] [CharP B p] [IsPrecomplete (maximalIdeal B) B]
    (res : ∀ b : B, ∃ a : B, a ^ p - b ∈ maximalIdeal B)
    {t : B} (ht : Irreducible t) :
    IntermediateField.adjoin (frobeniusPowers K L p 1) {algebraMap B L t} = ⊤ := by
  let E := frobeniusPowers K L p 1
  let M := IntermediateField.adjoin E {algebraMap B L t}
  have gen := ((IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht).symm
  have mem (b : B) : algebraMap B L b ∈ M := by
    apply frobenius_induction res (Set.finite_singleton t) gen (fun x ↦ algebraMap B L x ∈ M)
      _ _ _ _ b
    · rintro x (rfl : x = t)
      exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    · intro x
      rw [map_pow]
      have hx : algebraMap B L x ^ p ∈ E :=
        (mem_frobeniusPowers K L p 1 _).mpr ⟨_, by rw [pow_one]⟩
      exact M.algebraMap_mem (⟨_, hx⟩ : E)
    · intro x y hx hy
      rw [map_add]
      exact M.add_mem hx hy
    · intro x y hx hy
      rw [map_mul]
      exact M.mul_mem hx hy
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective B z
  exact M.div_mem (mem x) (mem y)

/-- A vanishing differential module would make the finite purely inseparable
extension over the p-th powers separable, contradicting the uniformizer. -/
theorem dvr_fraction_differential (K : Type u) [Field K] [PerfectField K] [Algebra K L]
    [CharP K p] [CharP B p] [IsPrecomplete (maximalIdeal B) B]
    (res : ∀ b : B, ∃ a : B, a ^ p - b ∈ maximalIdeal B) :
    Nontrivial (KaehlerDifferential K L) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B
  let E := frobeniusPowers K L p 1
  have gen := dvr_frobenius_generator (L := L) K res ht
  have : Algebra.EssFiniteType E L := IntermediateField.fg_top_iff.mp
    (gen ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_singleton (algebraMap B L t)))
  by_contra! h
  have : Algebra.FormallyUnramified K L := ⟨h⟩
  have := Algebra.FormallyUnramified.of_restrictScalars K E L
  have := Algebra.FormallyUnramified.isSeparable E L
  obtain ⟨y, hy⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable E L
    (algebraMap B L t)
  obtain ⟨x, hx⟩ := (mem_frobeniusPowers K L p 1 y.val).mp y.property
  rw [pow_one] at hx
  exact uniformizer_not_power p ht x (hx.trans hy)

/-- At the kernel of a surjection onto a complete DVR, the residue field
is the fraction field of that DVR. -/
theorem quotient_dvr_differential (K : Type u) [Field K] [PerfectField K] [CharP K p]
    [CharP B p] [IsPrecomplete (maximalIdeal B) B]
    (res : ∀ b : B, ∃ a : B, a ^ p - b ∈ maximalIdeal B)
    (f : A →+* B) (onto : Function.Surjective f) [h : (RingHom.ker f).IsPrime]
    [Algebra K (RingHom.ker f).ResidueField] :
    Nontrivial (KaehlerDifferential K (RingHom.ker f).ResidueField) := by
  let P := RingHom.ker f
  let e := (RingHom.quotientKerEquivOfSurjective (f := f) onto).symm
  let _ : Algebra B P.ResidueField :=
    ((algebraMap (A ⧸ P) P.ResidueField).comp e.toRingHom).toAlgebra
  have : IsFractionRing B P.ResidueField := IsFractionRing.of_ringEquiv_left e fun _ ↦ rfl
  exact dvr_fraction_differential (L := P.ResidueField) K res

open AlgebraicGeometry
namespace ValuedBranch
variable [IsAlgClosed K] [CharP K p] {X : Scheme.{u}} [IsIntegral X]
  [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
  {s : ℕ → PointGerm.{u}} {b : ValuedBranch K X s} [IsNoetherianRing b.V]
  {n : ℕ} {t : X.functionField}

omit [PerfectField K] [Fact p.Prime] in
/-- The valuation residue field has p-th roots supplied by constants. -/
theorem valuation_roots (b : ValuedBranch K X s) (hp : 0 < p)
    (dim : topologicalKrullDim X = 2) (x : b.V) :
    ∃ y : b.V, y ^ p - x ∈ maximalIdeal b.V := by
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right (by omega)⟩
  obtain ⟨c, hc⟩ := (b.residue_bijective hp dim).surjective (residue b.V x)
  obtain ⟨a, rfl⟩ := surjective_frobenius K p c
  refine ⟨b.constants a, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← map_pow]
  exact hc

omit [PerfectField K] [Fact p.Prime] in
/-- The generic point of the formal curve has a nonzero residue differential. -/
theorem curve_differential (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) [(b.curveIdeal n).IsPrime]
    [Algebra K (b.curveIdeal n).ResidueField] :
    Nontrivial (KaehlerDifferential K (b.curveIdeal n).ResidueField) := by
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right (by omega)⟩
  have := b.isDVR
  have : CharP b.V p := charP_of_injective_ringHom b.constants.injective p
  have : CharP (Hat b.V) p := charP_of_injective_ringHom (f := algebraMap b.V (Hat b.V))
    (AdicCompletion.of_injective (maximalIdeal b.V) b.V) p
  have : IsAdicComplete (maximalIdeal (Hat b.V)) (Hat b.V) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal b.V) (Hat b.V)).mpr
      (AdicCompletion.isAdicComplete (IsNoetherian.noetherian _))
  exact quotient_dvr_differential K (hat_frobenius_residue (b.valuation_roots hp dim))
    (b.toDVR n) (curve_properties hp dim stable).1

omit [PerfectField K] [Fact p.Prime] in
/-- The local ring at the curve prime has embedding dimension at most one. -/
theorem curve_principal (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) :
    ∃ _ : (b.curveIdeal n).IsPrime,
      (maximalIdeal (Localization.AtPrime (b.curveIdeal n))).IsPrincipal := by
  have := (b.chart_dimension n).1
  obtain ⟨prime, alg, bound⟩ := curve_local_rank hp dim stable
  refine ⟨prime, ?_⟩
  exact principal_of_differential_bound (A := Localization.AtPrime (b.curveIdeal n))
    (L := (b.curveIdeal n).ResidueField) residue_surjective bound
    (curve_differential hp dim stable)

end ValuedBranch

/-- The dimension formula on a completed Cohen–Macaulay surface gives
height one for the kernel of a surjection onto a DVR. -/
theorem completed_curve_dim {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (cm : Module.IsCohenMacaulay R R) (dim : ringKrullDim R = 2)
    (f : Hat R →+* B) (onto : Function.Surjective f) [(RingHom.ker f).IsPrime] :
    ringKrullDim (Localization.AtPrime (RingHom.ker f)) = 1 := by
  have hc : Module.IsCohenMacaulay (Hat R) (Hat R) :=
    (Module.isCohenMacaulay_self_iff_of_flat_of_map_maximalIdeal_eq
      AdicCompletion.maximalIdeal_eq_map.symm).mpr cm
  have h := hc.height_add_ringKrullDim_quotient (RingHom.ker f)
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := f) onto),
    IsDiscreteValuationRing.ringKrullDim_eq_one B,
    TauCeti.AdicCompletion.ringKrullDim_eq le_rfl, dim] at h
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker f) _]
  have hh : (RingHom.ker f).height + 1 = 2 := by
    apply WithBot.coe_eq_coe.mp
    simpa using h
  have e : (RingHom.ker f).height = 1 :=
    ENat.add_left_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤) (hh.trans (by norm_num))
  rw [e, WithBot.coe_one]

namespace ValuedBranch

variable {X : Scheme.{u}} [IsIntegral X] {s : ℕ → PointGerm.{u}}

omit [PerfectField K] in
/-- The chart is a copy of a normal surface stalk, hence Cohen–Macaulay. -/
theorem chart_cm (b : ValuedBranch K X s) (n : ℕ) :
    Module.IsCohenMacaulay (b.rings n).toSubring (b.rings n).toSubring := by
  have step := (b.steps n).step
  have real := b.stalks n
  generalize s n = x at real step
  generalize s (n + 1) = y at step
  cases step with
  | @above Y int norm f ft qc d x hx Z iz nz q fin modif z hz over loc =>
    obtain ⟨e⟩ := (show Nonempty (Y.presheaf.stalk x ≃+* (b.rings n).toSubring) from real)
    have := isNoetherian_of_finiteType f
    have : Ring.KrullDimLE 2 (Y.presheaf.stalk x) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_eq_of_ringEquiv e, (b.chart_dimension n).2]
      norm_num
    exact e.isCohenMacaulay_self_iff.mp
      Module.isCohenMacaulay_self_of_isIntegrallyClosed_of_krullDimLE_two

variable [IsAlgClosed K] [CharP K p] [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] {b : ValuedBranch K X s} [IsNoetherianRing b.V]
  {n : ℕ} {t : X.functionField}

omit [PerfectField K] [Fact p.Prime] in
/-- The generic point of each stable formal curve has a one-dimensional
regular local ring. -/
theorem curve_regular (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) :
    ∃ _ : (b.curveIdeal n).IsPrime,
      IsRegularLocalRing (Localization.AtPrime (b.curveIdeal n)) ∧
      ringKrullDim (Localization.AtPrime (b.curveIdeal n)) = 1 := by
  obtain ⟨prime, principal⟩ := curve_principal hp dim stable
  obtain ⟨noeth, d⟩ := b.chart_dimension n
  have := b.isDVR
  have one := completed_curve_dim (b.chart_cm n) d (b.toDVR n) (curve_properties hp dim stable).1
  refine ⟨prime, ?_, one⟩
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, one]
  exact_mod_cast finrank_cotangentSpace_le_one_iff.mpr principal

end ValuedBranch
end Surfaces.Geonormal.Taylor
