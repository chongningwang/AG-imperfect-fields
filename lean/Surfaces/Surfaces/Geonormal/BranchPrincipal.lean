/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchConormal
import all Surfaces.Geonormal.BranchTransform
import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.Ideal.KrullIntersection

/-! # Principalization of the extended curve ideal along a stable branch -/

public section
open IsLocalRing Submodule.IsPrincipal
namespace Surfaces.Geonormal.Taylor

universe u
variable {R S : Type u} [CommRing R] [CommRing S]

/-- Clear all denominators at once in an inclusion of localized ideals. -/
theorem clear_ideal_denominators (M : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] (I J : Ideal R) (fg : I.FG)
    (le : I.map (algebraMap R S) ≤ J.map (algebraMap R S)) :
    ∃ d ∈ M, ∀ z ∈ I, d * z ∈ J := by
  induction I, fg using Submodule.fg_induction with
  | singleton x =>
    have hx := le (Ideal.mem_map_of_mem (algebraMap R S) (Ideal.mem_span_singleton_self x))
    obtain ⟨d, hd, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S J x).mp hx
    refine ⟨d, hd, fun z hz ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [← mul_assoc]
    exact Ideal.mul_mem_right _ _ h
  | sup A B _ _ ha hb =>
    rw [Ideal.map_sup, sup_le_iff] at le
    obtain ⟨d, hd, da⟩ := ha le.1
    obtain ⟨e, he, eb⟩ := hb le.2
    refine ⟨d * e, M.mul_mem hd he, fun z hz ↦ ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add, mul_right_comm d e a, mul_assoc d e b]
    exact J.add_mem (J.mul_mem_right _ (da a ha)) (J.mul_mem_left _ (eb b hb))

/-- A generator at the prime can be chosen in the original ideal. A single
element outside the prime clears the coefficients of all its equations. -/
theorem clear_principal_prime [IsNoetherianRing R] (P : Ideal R) [P.IsPrime]
    (principal : (maximalIdeal (Localization.AtPrime P)).IsPrincipal) :
    ∃ x ∈ P, ∃ d ∉ P, ∀ z ∈ P, x ∣ d * z := by
  let A := Localization.AtPrime P
  let m := maximalIdeal A
  have gen : generator m ∈ P.map (algebraMap R A) := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P A]
    exact generator_mem m
  obtain ⟨⟨x, s⟩, eq⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl A).mp gen
  have le : P.map (algebraMap R A) ≤ (Ideal.span {x.val}).map (algebraMap R A) := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal P A, Ideal.map_span, Set.image_singleton,
      ← span_singleton_generator (maximalIdeal A), Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton]
    obtain ⟨a, ha⟩ : algebraMap R A s.val ∣ 1 := (IsLocalization.map_units A s).dvd
    refine ⟨a, ?_⟩
    change generator m = algebraMap R A x.val * a
    change generator m * algebraMap R A s.val = algebraMap R A x.val at eq
    rw [← eq, mul_assoc, ← ha, mul_one]
  obtain ⟨d, hd, h⟩ := clear_ideal_denominators P.primeCompl A _ _ P.fg_of_isNoetherianRing le
  exact ⟨x, x.property, d, hd, fun z hz ↦ Ideal.mem_span_singleton.mp (h z hz)⟩

/-- If every image is either divisible by the cutoff power or a smaller power
times a unit, a set containing the cutoff power up to a unit has a least divisor. -/
theorem least_image_divisor (f : R →+* S) (t : S) (k : ℕ)
    (compare : ∀ a, t ^ k ∣ f a ∨ ∃ i < k, ∃ u : S, IsUnit u ∧ f a = t ^ i * u)
    (C : Set R) (cutoff : ∃ d ∈ C, ∃ u : S, IsUnit u ∧ f d = t ^ k * u) :
    ∃ a ∈ C, ∀ b ∈ C, f a ∣ f b := by
  classical
  let good (i : ℕ) := ∃ a ∈ C, ∃ u : S, IsUnit u ∧ f a = t ^ i * u
  have ex : ∃ i, good i := ⟨k, cutoff⟩
  obtain ⟨a, ha, u, hu, eq⟩ := Nat.find_spec ex
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  rw [eq]
  have h : t ^ Nat.find ex ∣ f b := by
    rcases compare b with big | ⟨i, _, v, hv, e⟩
    · exact dvd_trans (pow_dvd_pow t (Nat.find_min' ex cutoff)) big
    · have le : Nat.find ex ≤ i := Nat.find_min' ex ⟨b, hb, v, hv, e⟩
      rw [e]
      exact dvd_mul_of_dvd_left (pow_dvd_pow t le) _
  simpa only [mul_one] using mul_dvd_mul h (hu.dvd : u ∣ 1)

/-- Compare the coefficients after clearing a common denominator. Only its
image needs to be a non-zero-divisor. -/
theorem principal_image (f : R →+* S) (I : Ideal R) {x d : R} (hx : x ∈ I)
    (clear : ∀ z ∈ I, x ∣ d * z) (reg : IsRegular (f d))
    (t : S) (k : ℕ) (unit : ∃ u : S, IsUnit u ∧ f d = t ^ k * u)
    (compare : ∀ a, t ^ k ∣ f a ∨ ∃ i < k, ∃ u : S, IsUnit u ∧ f a = t ^ i * u) :
    ∃ z ∈ I, I.map f = Ideal.span {f z} := by
  let C : Set R := {a | ∃ z ∈ I, d * z = x * a}
  obtain ⟨a, ⟨z, hz, eq⟩, least⟩ :=
    least_image_divisor f t k compare C ⟨d, ⟨x, hx, mul_comm d x⟩, unit⟩
  refine ⟨z, hz, le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem f hz))⟩
  intro w hw
  obtain ⟨b, hb⟩ := clear w hw
  obtain ⟨c, hc⟩ := least b ⟨w, hw, hb⟩
  refine Ideal.mem_span_singleton.mpr ⟨c, reg.left ?_⟩
  change f d * f w = f d * (f z * c)
  rw [← map_mul, hb, map_mul, hc, ← mul_assoc, ← map_mul, ← eq, map_mul, mul_assoc]

open AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace ValuedBranch
variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {s : ℕ → PointGerm.{u}} {b : ValuedBranch K X s} {n : ℕ} {t : X.functionField}

attribute [local instance] chartNoeth

/-- Flatness of completion allows cancellation of the exceptional parameter. -/
theorem parameter_regular (ht : b.Parameter n t) : IsRegular ht.value := by
  let a : (b.rings n).toSubring := ⟨t, ht.mem⟩
  have ne : a ≠ 0 := fun h ↦ ht.ne (congrArg Subtype.val h)
  have h : IsSMulRegular (b.rings n).toSubring a := (IsRegular.of_ne_zero ne).left
  have reg : IsSMulRegular (Hat (b.rings n).toSubring) ht.value :=
    h.of_flat (S := Hat (b.rings n).toSubring)
  exact ⟨reg, fun x y eq ↦ reg (by simpa only [smul_eq_mul, mul_comm] using eq)⟩

/-- After k steps each element is divisible by the k-th power of the parameter
or is a smaller power times a unit. -/
theorem along_compare (stable : ∀ i ≥ n, b.Parameter i t) (k : ℕ)
    (a : Hat (b.rings n).toSubring) :
    let u := (stable (n + k) (Nat.le_add_right n k)).value
    u ^ k ∣ b.along n k a ∨ ∃ i < k, ∃ y, IsUnit y ∧ b.along n k a = u ^ i * y := by
  induction k with
  | zero => exact .inl (by rw [pow_zero]; exact one_dvd _)
  | succ k ih =>
    have ht := stable (n + k) (Nat.le_add_right n k)
    let f := b.transition (n + k)
    change ht.exceptional ^ (k + 1) ∣ f (b.along n k a) ∨
      ∃ i < k + 1, ∃ y, IsUnit y ∧ f (b.along n k a) = ht.exceptional ^ i * y
    have e : f ht.value = ht.exceptional := parameter_transition ht
    rcases ih with ⟨z, hz⟩ | ⟨i, hi, z, unit, hz⟩
    · rw [hz, map_mul, map_pow, e]
      by_cases unit : IsUnit z
      · exact .inr ⟨k, k.lt_succ_self, f z, unit.map f, rfl⟩
      have mem : z ∈ maximalIdeal (Hat (b.rings (n + k)).toSubring) := unit
      have div := Ideal.mem_map_of_mem (b.transition (n + k)) mem
      rw [transition_maximal ht, Ideal.mem_span_singleton] at div
      left
      rw [pow_succ]
      exact mul_dvd_mul (dvd_refl _) div
    · right
      refine ⟨i, hi.trans k.lt_succ_self, f z, unit.map f, ?_⟩
      rw [hz, map_mul, map_pow, e]

variable [IsNoetherianRing b.V] [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] [IsAlgClosed K] {p : ℕ} [CharP K p]

/-- On every sufficiently late chart the extension of the original curve ideal
is generated by the pullback of one fixed equation of the original curve. -/
theorem eventually_principal (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) :
    ∃ z ∈ b.curveIdeal n, ∃ k, ∀ j ≥ k,
      (b.curveIdeal n).map (b.along n j) = Ideal.span {b.along n j z} := by
  obtain ⟨prime, principal⟩ := curve_principal hp dim stable
  obtain ⟨x, hx, d, hd, clear⟩ := clear_principal_prime (b.curveIdeal n) principal
  obtain ⟨k, u, unit, eq⟩ := eventual_unit stable hd
  have reg : IsRegular (b.along n k d) := by
    rw [eq]
    exact ((parameter_regular _).pow k).mul unit.isRegular
  obtain ⟨z, hz, span⟩ := principal_image (b.along n k) _ hx clear reg _ k
    ⟨u, unit, eq⟩ (along_compare stable k)
  refine ⟨z, hz, k, fun j hj ↦ ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact span
  | succ j _ ih =>
    change (b.curveIdeal n).map ((b.transition (n + j)).comp (b.along n j)) =
      Ideal.span {b.transition (n + j) (b.along n j z)}
    rw [← Ideal.map_map, ih, Ideal.map_span, Set.image_singleton]

end ValuedBranch

/-- Saturate an ideal in the completion of a local domain with respect to
the nonzero elements of the original domain. -/
def chartSaturation [IsDomain R] [IsLocalRing R] (I : Ideal (Hat R)) : Ideal (Hat R) where
  carrier := {y | ∃ d : R, d ≠ 0 ∧ algebraMap R (Hat R) d * y ∈ I}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨d, hd, dx⟩ ⟨e, he, ey⟩
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    rw [map_mul, mul_add, mul_right_comm _ _ x, mul_assoc _ _ y]
    exact I.add_mem (I.mul_mem_right _ dx) (I.mul_mem_left _ ey)
  smul_mem' := by
    rintro a x ⟨d, hd, dx⟩
    refine ⟨d, hd, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact I.mul_mem_left _ dx

namespace ValuedBranch
variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {s : ℕ → PointGerm.{u}} {b : ValuedBranch K X s} {n : ℕ} {t : X.functionField}

theorem along_of (b : ValuedBranch K X s) (n k : ℕ) (a : (b.rings n).toSubring) :
    b.along n k (algebraMap (b.rings n).toSubring _ a) =
      algebraMap (b.rings (n + k)).toSubring _
        ⟨a.val, (b.strict.monotone (Nat.le_add_right n k)).1 a.property⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [along, RingHom.comp_apply, ih]
    unfold transition
    erw [hatMap_of]
    rfl

variable [IsNoetherianRing b.V]

/-- The difference between an algebraic element of the new chart and a
formal lift with the same valuation image lies in the saturation. -/
theorem algebraic_difference (k : ℕ) (a : (b.rings (n + k)).toSubring)
    (z : Hat (b.rings n).toSubring)
    (eq : b.toDVR n z = b.toDVR (n + k) (algebraMap (b.rings (n + k)).toSubring _ a)) :
    algebraMap (b.rings (n + k)).toSubring _ a - b.along n k z ∈
      chartSaturation ((b.curveIdeal n).map (b.along n k)) := by
  obtain ⟨d, hd, ne, mem⟩ := b.exists_denominator n a.val
  let D : (b.rings n).toSubring := ⟨d, hd⟩
  let C : (b.rings n).toSubring := ⟨a.val * d, mem⟩
  let D' : (b.rings (n + k)).toSubring :=
    ⟨d, (b.strict.monotone (Nat.le_add_right n k)).1 hd⟩
  let i := algebraMap (b.rings n).toSubring (Hat (b.rings n).toSubring)
  let j := algebraMap (b.rings (n + k)).toSubring (Hat (b.rings (n + k)).toSubring)
  have h : j D' * (j a - b.along n k z) = b.along n k (i C - i D * z) := by
    unfold i
    rw [mul_sub, map_sub, map_mul, along_of, along_of, mul_comm (j D'), ← map_mul]
    rfl
  refine ⟨D', fun h ↦ ne (congrArg Subtype.val h), ?_⟩
  change j D' * (j a - b.along n k z) ∈ _
  rw [h]
  apply Ideal.mem_map_of_mem
  change b.toDVR n _ = 0
  rw [← along_image k, ← h, map_mul, map_sub, along_image, eq, sub_self, mul_zero]

variable [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
  [IsAlgClosed K] {p : ℕ} [CharP K p]

attribute [local instance] chartNoeth

/-- The entire new curve ideal is recovered by saturating the extended
old ideal with respect to nonzero elements of the uncompleted chart. -/
theorem curve_saturation (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) (k : ℕ) :
    b.curveIdeal (n + k) = chartSaturation ((b.curveIdeal n).map (b.along n k)) := by
  have := b.isDVR
  have later : ∀ i ≥ n + k, b.Parameter i t :=
    fun i hi ↦ stable i ((Nat.le_add_right n k).trans hi)
  obtain ⟨onto, _, _, _⟩ := curve_properties hp dim stable
  obtain ⟨onto', prime, _, zero⟩ := curve_properties hp dim later
  have : IsLocalHom (b.toDVR n) := IsLocalHom.of_surjective _ onto
  have : IsLocalHom (b.toDVR (n + k)) := IsLocalHom.of_surjective _ onto'
  let A := Hat (b.rings n).toSubring
  let B := Hat (b.rings (n + k)).toSubring
  let J := chartSaturation ((b.curveIdeal n).map (b.along n k))
  apply le_antisymm
  · intro y hy
    change b.toDVR (n + k) y = 0 at hy
    change y ∈ J
    rw [← (maximalIdeal B).iInf_sup_pow_eq_of_le_jacobson
      (ringJacobson_eq_maximalIdeal B).ge J]
    apply Ideal.mem_iInf.mpr
    intro r
    obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (maximalIdeal (b.rings (n + k)).toSubring).fg_of_isNoetherianRing r y
    rw [Ideal.map_pow, ← AdicCompletion.maximalIdeal_eq_map] at ha
    let j := algebraMap (b.rings (n + k)).toSubring B
    have mem : b.toDVR (n + k) (j a) ∈ (maximalIdeal A ^ r).map (b.toDVR n) := by
      rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ onto,
        ← map_maximalIdeal_of_surjective _ onto', ← Ideal.map_pow]
      have h := Ideal.mem_map_of_mem (b.toDVR (n + k)) ha
      rw [map_sub, hy, zero_sub] at h
      exact (Ideal.neg_mem_iff _).mp h
    obtain ⟨z, hz, eq⟩ := (Ideal.mem_map_iff_of_surjective _ onto).mp mem
    have small : b.along n k z ∈ maximalIdeal B ^ r := by
      have le : (maximalIdeal A).map (b.along n k) ≤ maximalIdeal B := by
        rw [← maximalIdeal_comap (b.toDVR (n + k)), Ideal.map_le_iff_le_comap,
          Ideal.comap_comap, show (b.toDVR (n + k)).comp (b.along n k) = b.toDVR n from
            RingHom.ext (along_image k), maximalIdeal_comap]
      apply Ideal.pow_right_mono le r
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hz
    refine Submodule.mem_sup.mpr ⟨_, algebraic_difference k a z eq, _,
      Ideal.add_mem _ ha small, ?_⟩
    abel
  · rintro y ⟨d, ne, hd⟩
    have le : (b.curveIdeal n).map (b.along n k) ≤ b.curveIdeal (n + k) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change b.toDVR (n + k) (b.along n k x) = 0
      rw [along_image]
      exact hx
    apply (prime.mem_or_mem (le hd)).resolve_left
    intro bad
    apply ne
    rw [← Ideal.mem_bot, ← zero]
    exact bad

/-- After localization at the new curve prime the extended ideal is the
whole maximal ideal, since every algebraic denominator becomes a unit. -/
theorem curve_local_extension (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) (k : ℕ) [(b.curveIdeal (n + k)).IsPrime] :
    let P := b.curveIdeal (n + k)
    ((b.curveIdeal n).map (b.along n k)).map (algebraMap _ (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P) := by
  let P := b.curveIdeal (n + k)
  let J := (b.curveIdeal n).map (b.along n k)
  let A := Localization.AtPrime P
  let f := algebraMap (Hat (b.rings (n + k)).toSubring) A
  have sat : P = chartSaturation J := curve_saturation hp dim stable k
  have later : ∀ i ≥ n + k, b.Parameter i t :=
    fun i hi ↦ stable i ((Nat.le_add_right n k).trans hi)
  have zero := (curve_properties hp dim later).2.2.2
  change J.map f = maximalIdeal A
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P A]
  apply le_antisymm
  · apply Ideal.map_mono
    intro y hy
    rw [sat]
    exact ⟨1, one_ne_zero, by simpa using hy⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    rw [sat] at hy
    obtain ⟨d, ne, hd⟩ := hy
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A J y).mpr
    refine ⟨algebraMap (b.rings (n + k)).toSubring _ d, ?_, hd⟩
    intro bad
    apply ne
    rw [← Ideal.mem_bot, ← zero]
    exact bad

/-- One fixed equation pulls back to a uniformizer at the generic point
of every sufficiently late formal curve. -/
theorem eventually_uniformizer (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) :
    ∃ z ∈ b.curveIdeal n, ∃ k, ∀ j ≥ k,
      ∃ _ : (b.curveIdeal (n + j)).IsPrime,
        Irreducible (algebraMap _ (Localization.AtPrime (b.curveIdeal (n + j)))
          (b.along n j z)) := by
  obtain ⟨z, hz, k, gen⟩ := eventually_principal hp dim stable
  refine ⟨z, hz, k, fun j hj ↦ ?_⟩
  have later : ∀ i ≥ n + j, b.Parameter i t :=
    fun i hi ↦ stable i ((Nat.le_add_right n j).trans hi)
  obtain ⟨prime, reg, one⟩ := curve_regular hp dim later
  have := TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr one
  refine ⟨prime, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ?_⟩
  have eq := curve_local_extension hp dim stable j
  dsimp only at eq
  rw [gen j hj, Ideal.map_span, Set.image_singleton] at eq
  exact eq.symm

/-- A further transition carries the entire discrepancy between the extended
ideal and the intermediate curve ideal into a bounded power of the parameter.
The bound is uniform in the equation of the intermediate curve. -/
theorem curve_power_bound (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) (k : ℕ) :
    ∃ r : ℕ, ∀ y ∈ b.curveIdeal (n + k),
      (stable (n + k + r) (by omega)).value ^ r * b.along (n + k) r y ∈
        ((b.curveIdeal n).map (b.along n k)).map (b.along (n + k) r) := by
  have later : ∀ i ≥ n + k, b.Parameter i t :=
    fun i hi ↦ stable i ((Nat.le_add_right n k).trans hi)
  have prime := (curve_properties hp dim later).2.1
  let P := b.curveIdeal (n + k)
  let J := (b.curveIdeal n).map (b.along n k)
  let A := Localization.AtPrime P
  have eq : J.map (algebraMap _ A) = maximalIdeal A := curve_local_extension hp dim stable k
  have le : P.map (algebraMap _ A) ≤ J.map (algebraMap _ A) := by
    rw [eq, IsLocalization.AtPrime.map_eq_maximalIdeal P A]
  obtain ⟨d, hd, clear⟩ :=
    clear_ideal_denominators P.primeCompl A P J P.fg_of_isNoetherianRing le
  obtain ⟨r, u, unit, e⟩ := eventual_unit later (show d ∉ b.curveIdeal (n + k) from hd)
  refine ⟨r, fun y hy ↦ ?_⟩
  have h := Ideal.mem_map_of_mem (b.along (n + k) r) (clear y hy)
  rw [map_mul, e, mul_comm _ u, mul_assoc] at h
  exact (Ideal.unit_mul_mem_iff_mem _ unit).mp h

end ValuedBranch
end Surfaces.Geonormal.Taylor
