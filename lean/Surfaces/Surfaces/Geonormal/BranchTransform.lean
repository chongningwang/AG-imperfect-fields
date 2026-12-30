/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchCompletion
public import Surfaces.Geonormal.PowerSeriesPresentation
import all Surfaces.Geonormal.BranchCompletion
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-! # Transforms of formal curves along a valued branch -/

public section
noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Geonormal.Taylor

universe u
variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

def hatMap (f : R →+* S) (h : IsLocalHom f) : Hat R →+* Hat S :=
  (AdicCompletion.mapₐ f.toIntAlgHom (I := maximalIdeal R) (I' := maximalIdeal S)
    (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le f))).toRingHom

theorem hatMap_of (f : R →+* S) (h : IsLocalHom f) (a : R) :
    hatMap f h (algebraMap R _ a) = algebraMap S _ (f a) :=
  AdicCompletion.mapₐ_of f.toIntAlgHom (I := maximalIdeal R) (I' := maximalIdeal S)
    (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le f)) a

variable [IsNoetherianRing R] [IsNoetherianRing S]

omit [IsNoetherianRing S] in
theorem hat_maximal (f : R →+* S) (φ : Hat R →+* Hat S)
    (comm : ∀ a, φ (algebraMap R _ a) = algebraMap S _ (f a)) :
    (maximalIdeal (Hat R)).map φ = ((maximalIdeal R).map f).map (algebraMap S (Hat S)) := by
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, Ideal.map_map,
    show φ.comp (algebraMap R _) = (algebraMap S _).comp f from RingHom.ext comm]

theorem hatMap_unique (f : R →+* S) (h : IsLocalHom f) (φ : Hat R →+* Hat S)
    (comm : ∀ a, φ (algebraMap R _ a) = algebraMap S _ (f a)) : φ = hatMap f h := by
  apply RingHom.ext
  intro x
  suffices φ x - hatMap f h x ∈ ⨅ n : ℕ, maximalIdeal (Hat S) ^ n by
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
      Ideal.mem_bot, sub_eq_zero] at this
  apply Ideal.mem_iInf.mpr
  intro n
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (maximalIdeal R).fg_of_isNoetherianRing n x
  rw [Ideal.map_pow, ← AdicCompletion.maximalIdeal_eq_map] at ha
  have lift (ψ : Hat R →+* Hat S) (e : ∀ a, ψ (algebraMap R _ a) = algebraMap S _ (f a)) :
      ψ x - algebraMap S _ (f a) ∈ maximalIdeal (Hat S) ^ n := by
    rw [← e, ← map_sub]
    have le : (maximalIdeal (Hat R)).map ψ ≤ maximalIdeal (Hat S) := by
      rw [hat_maximal f ψ e, AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.map_mono (map_maximalIdeal_le f)
    apply Ideal.pow_right_mono le n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem ψ ha
  simpa only [sub_sub_sub_cancel_right] using
    Ideal.sub_mem _ (lift φ comm) (lift _ (hatMap_of f h))

namespace ValuedBranch
variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {s : ℕ → PointGerm.{u}} (b : ValuedBranch K X s)

def chartMap (n : ℕ) : (b.rings n).toSubring →+* (b.rings (n+1)).toSubring :=
  Subring.inclusion (b.strict.monotone n.le_succ).1

def transition (n : ℕ) := hatMap (b.chartMap n) (b.strict.monotone n.le_succ).2

def toDVR (n : ℕ) := hatMap (b.inclusion n) (b.dominates n).2

abbrev curveIdeal (n : ℕ) := RingHom.ker (b.toDVR n)

local instance chartNoeth (n : ℕ) : IsNoetherianRing (b.rings n).toSubring :=
  (b.chart_dimension n).1

variable [IsNoetherianRing b.V]

theorem triangle (n : ℕ) (x : Hat (b.rings n).toSubring) :
    b.toDVR (n+1) (b.transition n x) = b.toDVR n x := by
  have := (b.chart_dimension n).1
  suffices (b.toDVR (n+1)).comp (b.transition n) = b.toDVR n from DFunLike.congr_fun this x
  apply hatMap_unique
  intro a
  unfold transition toDVR
  erw [RingHom.comp_apply, hatMap_of, hatMap_of]
  rfl

theorem curve_comap (n : ℕ) :
    (b.curveIdeal (n+1)).comap (b.transition n) = b.curveIdeal n := by
  ext x
  change b.toDVR (n+1) (b.transition n x) = 0 ↔ b.toDVR n x = 0
  rw [b.triangle]

variable {b} {n : ℕ} {t : X.functionField}

theorem curve_properties [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [IsAlgClosed K] {p : ℕ} [CharP K p] (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) :
    Function.Surjective (b.toDVR n) ∧ (b.curveIdeal n).IsPrime ∧ b.curveIdeal n ≠ ⊥ ∧
      (b.curveIdeal n).comap (algebraMap (b.rings n).toSubring _) = ⊥ := by
  have := (b.chart_dimension n).1
  obtain ⟨φ, onto, comm, rest⟩ := formal_curve hp dim stable
  have e : φ = b.toDVR n := hatMap_unique _ _ _ comm
  subst φ
  exact ⟨onto, rest⟩

def Parameter.exceptional (ht : b.Parameter n t) : Hat (b.rings (n+1)).toSubring :=
  algebraMap (b.rings (n+1)).toSubring _ ⟨t, (b.strict.monotone n.le_succ).1 ht.mem⟩

omit [IsNoetherianRing b.V] in
theorem transition_maximal (ht : b.Parameter n t) :
    (maximalIdeal (Hat (b.rings n).toSubring)).map (b.transition n) =
      Ideal.span {ht.exceptional} := by
  let d : (b.rings n).toSubring := ⟨t, ht.mem⟩
  have : IsLocalHom (b.inclusion n) := (b.dominates n).2
  have eq : (maximalIdeal (b.rings n).toSubring).map (b.chartMap n) =
      Ideal.span {b.chartMap n d} := by
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      have small : b.V.valuation a.val < 1 := (b.V.valuation_lt_one_iff (b.inclusion n a)).mp
        (map_maximalIdeal_le (b.inclusion n) (Ideal.mem_map_of_mem _ ha))
      exact Ideal.mem_span_singleton.mpr
        ⟨⟨_, ht.divides _ a.property small⟩, Subtype.ext (mul_div_cancel₀ _ ht.ne).symm⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      apply Ideal.mem_map_of_mem
      rw [← maximalIdeal_comap (b.inclusion n)]
      exact (b.V.valuation_lt_one_iff (b.inclusion n d)).mpr ht.small
  erw [hat_maximal (b.chartMap n) _ (hatMap_of _ _), eq, Ideal.map_span, Set.image_singleton]
  rfl

omit [IsNoetherianRing b.V] in
theorem exceptional_image (ht : b.Parameter n t) :
    b.toDVR (n+1) ht.exceptional =
      algebraMap b.V (Hat b.V) ⟨t, (b.dominates n).1 ht.mem⟩ := by
  unfold toDVR Parameter.exceptional
  erw [hatMap_of]
  rfl

theorem exceptional_nonzero (ht : b.Parameter n t) :
    b.toDVR (n+1) ht.exceptional ≠ 0 := by
  have := b.isDVR
  rw [exceptional_image]
  intro h
  apply ht.ne
  have e : (⟨t, (b.dominates n).1 ht.mem⟩ : b.V) = 0 := by
    apply AdicCompletion.of_injective (maximalIdeal b.V) b.V
    rw [map_zero]
    exact h
  exact congrArg Subtype.val e

/-- Pullback followed by division by the exceptional parameter preserves
vanishing on the formal curve. -/
theorem curve_division (ht : b.Parameter n t) (x : Hat (b.rings n).toSubring) :
    x ∈ b.curveIdeal n ↔ ∃ y ∈ b.curveIdeal (n+1), b.transition n x = ht.exceptional * y := by
  have := b.isDVR
  change b.toDVR n x = 0 ↔ _
  rw [← b.triangle]
  constructor
  · intro hx
    have mem : x ∈ maximalIdeal (Hat (b.rings n).toSubring) := by
      intro unit
      exact (unit.map ((b.toDVR (n+1)).comp (b.transition n))).ne_zero hx
    have div := Ideal.mem_map_of_mem (b.transition n) mem
    rw [transition_maximal ht, Ideal.mem_span_singleton] at div
    obtain ⟨y, hy⟩ := div
    rw [hy, map_mul] at hx
    exact ⟨y, (mul_eq_zero.mp hx).resolve_left (exceptional_nonzero ht), hy⟩
  · rintro ⟨y, hy, eq⟩
    rw [eq, map_mul, RingHom.mem_ker.mp hy, mul_zero]

def along (b : ValuedBranch K X s) (n : ℕ) :
    ∀ k : ℕ, Hat (b.rings n).toSubring →+* Hat (b.rings (n+k)).toSubring
  | 0 => RingHom.id _
  | k+1 => (b.transition (n+k)).comp (along b n k)

theorem along_image (k : ℕ) (x : Hat (b.rings n).toSubring) :
    b.toDVR (n+k) (b.along n k x) = b.toDVR n x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change b.toDVR (n+k+1) (b.transition (n+k) (b.along n k x)) = _
    rw [b.triangle, ih]

def Parameter.value (ht : b.Parameter n t) : Hat (b.rings n).toSubring :=
  algebraMap (b.rings n).toSubring _ ⟨t, ht.mem⟩

omit [IsNoetherianRing b.V] in
theorem parameter_transition (ht : b.Parameter n t) :
    b.transition n ht.value = ht.exceptional := by
  unfold transition Parameter.value
  erw [hatMap_of]
  rfl

theorem curve_iterate (stable : ∀ i ≥ n, b.Parameter i t)
    {x : Hat (b.rings n).toSubring} (hx : x ∈ b.curveIdeal n) (k : ℕ) :
    ∃ y ∈ b.curveIdeal (n+k),
      b.along n k x = (stable (n+k) (Nat.le_add_right n k)).value ^ k * y := by
  induction k with
  | zero => exact ⟨x, hx, by rw [pow_zero, one_mul]; rfl⟩
  | succ k ih =>
    obtain ⟨y, hy, eq⟩ := ih
    have ht := stable (n+k) (Nat.le_add_right n k)
    obtain ⟨z, hz, div⟩ := (curve_division ht y).mp hy
    refine ⟨z, hz, ?_⟩
    change b.transition (n+k) (b.along n k x) = ht.exceptional ^ (k+1) * z
    rw [eq, map_mul, map_pow, parameter_transition, div, pow_succ, mul_assoc]

omit [IsNoetherianRing b.V] in
theorem parameter_mem (ht : b.Parameter n t) :
    ht.value ∈ maximalIdeal (Hat (b.rings n).toSubring) := by
  have : IsLocalHom (b.inclusion n) := (b.dominates n).2
  rw [AdicCompletion.maximalIdeal_eq_map]
  apply Ideal.mem_map_of_mem
  rw [← maximalIdeal_comap (b.inclusion n)]
  exact (b.V.valuation_lt_one_iff (b.inclusion n ⟨_, ht.mem⟩)).mpr ht.small

omit [IsNoetherianRing b.V] in
theorem toDVR_maximal (n : ℕ) :
    (maximalIdeal (Hat (b.rings n).toSubring)).map (b.toDVR n) ≤
      (maximalIdeal b.V).map (algebraMap b.V (Hat b.V)) := by
  have : IsLocalHom (b.inclusion n) := (b.dominates n).2
  erw [hat_maximal (b.inclusion n) _ (hatMap_of _ _)]
  exact Ideal.map_mono (map_maximalIdeal_le _)

/-- Vanishing to arbitrarily high order along the charts detects precisely
the equations of the formal curve. -/
theorem curve_iff_orders (stable : ∀ i ≥ n, b.Parameter i t)
    (x : Hat (b.rings n).toSubring) :
    x ∈ b.curveIdeal n ↔ ∀ k : ℕ,
      b.along n k x ∈ maximalIdeal (Hat (b.rings (n+k)).toSubring) ^ k := by
  constructor
  · intro hx k
    obtain ⟨y, _, eq⟩ := curve_iterate stable hx k
    rw [eq]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (parameter_mem _) _)
  · intro h
    change b.toDVR n x = 0
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (Hat b.V))
      (maximalIdeal.isMaximal _).ne_top]
    apply Ideal.mem_iInf.mpr
    intro k
    rw [← along_image k, AdicCompletion.maximalIdeal_eq_map]
    apply Ideal.pow_right_mono (toDVR_maximal (b := b) (n+k)) k
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (h k)

/-- Every equation outside the curve ideal becomes a power of the exceptional
parameter times a unit on some later completed chart. -/
theorem eventual_unit (stable : ∀ i ≥ n, b.Parameter i t)
    {x : Hat (b.rings n).toSubring} (hx : x ∉ b.curveIdeal n) :
    ∃ (k : ℕ) (y : Hat (b.rings (n+k)).toSubring), IsUnit y ∧
      b.along n k x = (stable (n+k) (Nat.le_add_right n k)).value ^ k * y := by
  by_contra never
  apply hx
  apply (curve_iff_orders stable x).mpr
  have factor (k : ℕ) : ∃ y,
      b.along n k x = (stable (n+k) (Nat.le_add_right n k)).value ^ k * y := by
    induction k with
    | zero => exact ⟨x, by rw [pow_zero, one_mul]; rfl⟩
    | succ k ih =>
      obtain ⟨y, eq⟩ := ih
      have ht := stable (n+k) (Nat.le_add_right n k)
      have mem : y ∈ maximalIdeal (Hat (b.rings (n+k)).toSubring) :=
        fun unit ↦ never ⟨k, y, unit, eq⟩
      have div := Ideal.mem_map_of_mem (b.transition (n+k)) mem
      rw [transition_maximal ht, Ideal.mem_span_singleton] at div
      obtain ⟨z, hz⟩ := div
      refine ⟨z, ?_⟩
      change b.transition (n+k) (b.along n k x) = ht.exceptional ^ (k+1) * z
      rw [eq, map_mul, map_pow, parameter_transition, hz, pow_succ, mul_assoc]
  intro k
  obtain ⟨y, eq⟩ := factor k
  rw [eq]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (parameter_mem _) _)

end ValuedBranch
end Surfaces.Geonormal.Taylor
