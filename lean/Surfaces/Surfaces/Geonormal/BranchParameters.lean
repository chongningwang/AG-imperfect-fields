/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchResidue
import all Surfaces.Geonormal.BranchValuation

/-! # Exceptional parameters along a valued singular branch -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Geonormal.Taylor

universe u
variable {K : Type u} [Field K]

/-- If an extended ideal is principal in a local domain, some element of
the original ideal already generates the extension. -/
theorem exists_generator_of_principal_map {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain S] [IsLocalRing S] (f : R →+* S) (I : Ideal R) (h : (I.map f).IsPrincipal) :
    ∃ d ∈ I, ∀ a ∈ I, f d ∣ f a := by
  obtain ⟨t, ht⟩ := h.principal
  have div (a : R) (ha : a ∈ I) : t ∣ f a :=
    Ideal.mem_span_singleton.mp (by
      rw [← show I.map f = Ideal.span {t} from ht]
      exact Ideal.mem_map_of_mem f ha)
  by_cases zero : t = 0
  · subst t
    exact ⟨0, I.zero_mem, fun a ha ↦ by rw [map_zero]; exact div a ha⟩
  by_contra! bad
  have le : I.map f ≤ Ideal.span {t} * maximalIdeal S := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro d hd
    obtain ⟨r, hr⟩ := div d hd
    refine Ideal.mem_span_singleton_mul.mpr ⟨r, ?_, hr.symm⟩
    intro unit
    obtain ⟨a, ha, ne⟩ := bad d hd
    apply ne
    rw [hr]
    exact dvd_trans (by simpa using mul_dvd_mul_left t (show r ∣ 1 from IsUnit.dvd unit))
      (div a ha)
  obtain ⟨r, hr, eq⟩ := Ideal.mem_span_singleton_mul.mp
    (le (show t ∈ I.map f by rw [ht]; exact Ideal.subset_span (Set.mem_singleton t)))
  have : r = 1 := mul_left_cancel₀ zero (eq.trans (mul_one t).symm)
  exact hr (this.symm ▸ isUnit_one)

/-- In the common valuation ring the exceptional parameter can be chosen from
the image of the old maximal ideal. All quotients lie in the next stalk image. -/
theorem BranchStepOver.parameter {B : Type u} [CommRing B] [IsLocalRing B]
    {x y : PointGerm.{u}} {S T : Set B} (h : BranchStepOver K B y x S T) :
    ∃ d ∈ S, d ∈ maximalIdeal B ∧
      ∀ a ∈ S, a ∈ maximalIdeal B → ∃ r ∈ T, a = d * r := by
  cases h with
  | @above X int norm f ft qc dim x hx Z iz nz q fin modif z hz over g loc =>
    let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
    let φ := (π.stalkMap z).hom
    obtain ⟨d, hd, div⟩ := exists_generator_of_principal_map φ _
      (center_extension_principal x (hx.isClosed f dim) q z over)
    refine ⟨g (φ d), ⟨d, rfl⟩, ?_, ?_⟩
    · exact map_maximalIdeal_le (g.comp φ) (Ideal.mem_map_of_mem _ hd)
    · rintro _ ⟨a, rfl⟩ ha
      have mem : a ∈ maximalIdeal _ := by rw [← maximalIdeal_comap (g.comp φ)]; exact ha
      obtain ⟨r, hr⟩ := div a mem
      exact ⟨g r, ⟨r, rfl⟩, (congrArg g hr).trans (map_mul g _ _)⟩

namespace ValuedBranch

variable {X : Scheme.{u}} [IsIntegral X] {s : ℕ → PointGerm.{u}} (b : ValuedBranch K X s)

/-- There is a nonzero element of strictly positive order already at the first center. -/
theorem initial_nonunit :
    ∃ a ∈ (b.rings 0).toSubring, a ≠ 0 ∧ b.V.valuation a < 1 := by
  have lt : (b.rings 0).toSubring < (b.rings 1).toSubring :=
    lt_of_le_of_ne (b.strict (Nat.zero_lt_one)).le.1
      (fun e ↦ (b.strict Nat.zero_lt_one).ne (LocalSubring.toSubring_injective e))
  obtain ⟨y, _, hy⟩ := IsConcreteLE.exists_of_lt lt
  let R := X.presheaf.stalk b.center
  obtain ⟨a, d, hd, eq⟩ := IsFractionRing.div_surjective R y
  have mem (r : R) : algebraMap R X.functionField r ∈ (b.rings 0).toSubring := by
    rw [b.initial]
    exact ⟨r, rfl⟩
  have ne := map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R X.functionField) hd
  let D : (b.rings 0).toSubring := ⟨_, mem d⟩
  let i := Subring.inclusion (b.dominates 0).1
  refine ⟨_, mem d, ne, (b.V.valuation_le_one (i D)).lt_of_ne fun e ↦ ?_⟩
  have unit : IsUnit D := (b.dominates 0).2.map_nonunit D
    ((b.V.valuation_eq_one_iff (i D)).mpr e)
  obtain ⟨z, hz⟩ := (show D ∣ (⟨_, mem a⟩ : (b.rings 0).toSubring) from unit.dvd)
  have he : algebraMap R X.functionField a = algebraMap R X.functionField d * z.val :=
    congrArg Subtype.val hz
  apply hy
  rw [← eq, he, mul_div_cancel_left₀ _ ne]
  exact z.property

/-- An exceptional parameter at stage n is an old element that generates the
extended maximal ideal on the next chart. Valuations are multiplicative. -/
structure Parameter (n : ℕ) (d : X.functionField) : Prop where
  mem : d ∈ (b.rings n).toSubring
  ne : d ≠ 0
  small : b.V.valuation d < 1
  divides : ∀ a ∈ (b.rings n).toSubring, b.V.valuation a < 1 →
    a / d ∈ (b.rings (n + 1)).toSubring

theorem exists_parameter (n : ℕ) : ∃ d, b.Parameter n d := by
  obtain ⟨d, hd, md, fac⟩ := (b.steps n).parameter
  have ne : d.val ≠ 0 := by
    obtain ⟨a, ha, nz, small⟩ := b.initial_nonunit
    let x : b.V := ⟨a, (b.dominates 0).1 ha⟩
    have hx : x ∈ imageIn b.V.toLocalSubring (b.rings n) :=
      (b.strict.monotone (Nat.zero_le n)).1 ha
    obtain ⟨r, _, eq⟩ := fac x hx ((b.V.valuation_lt_one_iff x).mpr small)
    intro zero
    apply nz
    exact (congrArg Subtype.val eq).trans (show d.val * r.val = 0 by rw [zero, zero_mul])
  refine ⟨d.val, hd, ne, (b.V.valuation_lt_one_iff d).mp md, ?_⟩
  intro a ha small
  let x : b.V := ⟨a, (b.dominates n).1 ha⟩
  obtain ⟨r, hr, eq⟩ := fac x ha ((b.V.valuation_lt_one_iff x).mpr small)
  rw [show a = d.val * r.val from congrArg Subtype.val eq, mul_div_cancel_left₀ _ ne]
  exact hr

variable {b} {n : ℕ} {d e : X.functionField}

/-- The parameter attains the largest multiplicative value in the maximal ideal. -/
theorem Parameter.maximal (hd : b.Parameter n d) {a : X.functionField}
    (ha : a ∈ (b.rings n).toSubring) (small : b.V.valuation a < 1) :
    b.V.valuation a ≤ b.V.valuation d := by
  have h := (b.dominates (n + 1)).1 (hd.divides a ha small)
  have le := (b.V.valuation_le_one_iff (a / d)).mpr h
  rwa [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hd.ne))] at le

theorem Parameter.value_unique (hd : b.Parameter n d) (he : b.Parameter n e) :
    b.V.valuation d = b.V.valuation e :=
  le_antisymm (he.maximal hd.mem hd.small) (hd.maximal he.mem he.small)

theorem Parameter.value_le_next (hd : b.Parameter n d) (he : b.Parameter (n + 1) e) :
    b.V.valuation d ≤ b.V.valuation e :=
  he.maximal ((b.strict.monotone n.le_succ).1 hd.mem) hd.small

/-- The value changes strictly exactly when the residual quotient is a nonunit. -/
theorem Parameter.strict_iff (_hd : b.Parameter n d) (he : b.Parameter (n + 1) e) :
    b.V.valuation d < b.V.valuation e ↔ b.V.valuation (d / e) < 1 := by
  rw [map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr he.ne))]

/-- Choose parameters simultaneously along the branch. -/
theorem parameter_sequence (b : ValuedBranch K X s) :
    ∃ d : ℕ → X.functionField, (∀ n, b.Parameter n (d n)) ∧
      Monotone (fun n ↦ b.V.valuation (d n)) := by
  choose d hd using b.exists_parameter
  exact ⟨d, hd, monotone_nat_of_le_succ fun n ↦ (hd n).value_le_next (hd (n + 1))⟩

/-- An old element of maximal value still generates after extension, because
its quotient by a chosen parameter is a unit on the next chart. -/
theorem Parameter.replace (hd : b.Parameter n d) (mem : e ∈ (b.rings n).toSubring)
    (eq : b.V.valuation e = b.V.valuation d) : b.Parameter n e := by
  have small := eq.trans_lt hd.small
  let r : (b.rings (n + 1)).toSubring := ⟨e / d, hd.divides e mem small⟩
  let i := Subring.inclusion (b.dominates (n + 1)).1
  have pos := (Valuation.ne_zero_iff b.V.valuation).mpr hd.ne
  have unit : IsUnit r := by
    apply (b.dominates (n + 1)).2.map_nonunit
    apply (b.V.valuation_eq_one_iff (i r)).mpr
    change b.V.valuation (e / d) = 1
    rw [map_div₀, eq, div_self pos]
  refine ⟨mem, (Valuation.ne_zero_iff _).mp (eq.symm ▸ pos), small, ?_⟩
  intro a ha lt
  let x : (b.rings (n + 1)).toSubring := ⟨a / d, hd.divides a ha lt⟩
  obtain ⟨z, hz⟩ := (show r ∣ x from unit.dvd)
  have he : a / d = e / d * z.val := congrArg Subtype.val hz
  have ne : e / d ≠ 0 := div_ne_zero ((Valuation.ne_zero_iff _).mp (eq.symm ▸ pos)) hd.ne
  rw [← div_div_div_cancel_right₀ hd.ne a e, he, mul_div_cancel_left₀ _ ne]
  exact z.property

/-- In a Noetherian valuation ring the principal ideals of successive parameters
stabilize. One parameter from the first stable stage then works on every later chart. -/
theorem eventually_fixed_parameter (b : ValuedBranch K X s) [IsNoetherianRing b.V] :
    ∃ N : ℕ, ∃ d : X.functionField, ∀ n ≥ N, b.Parameter n d := by
  obtain ⟨p, hp, mono⟩ := b.parameter_sequence
  let t (n : ℕ) : b.V := ⟨p n, (b.dominates n).1 (hp n).mem⟩
  let I (n : ℕ) : Ideal b.V := Ideal.span {t n}
  have cmp (i j : ℕ) : I i ≤ I j ↔ b.V.valuation (p i) ≤ b.V.valuation (p j) := by
    unfold I
    rw [Ideal.span_singleton_le_span_singleton, b.V.valuation_le_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [mul_comm]; exact congrArg Subtype.val hz.symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext (show p i = p j * z.val from hz.symm.trans (mul_comm _ _))⟩
  let chain : ℕ →o Ideal b.V := ⟨I, fun i j le ↦ (cmp i j).mpr (mono le)⟩
  obtain ⟨N, stable⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  refine ⟨N, p N, fun n hn ↦ (hp n).replace ((b.strict.monotone hn).1 (hp N).mem) ?_⟩
  exact le_antisymm (mono hn) ((cmp n N).mp (stable n hn).ge)

variable [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
  [IsAlgClosed K] {p : ℕ} [CharP K p]

/-- One division with remainder in the next stalk. -/
theorem Parameter.expand (hd : b.Parameter n d) (hp : 0 < p)
    (dim : topologicalKrullDim X = 2) {a : X.functionField} (ha : a ∈ (b.rings n).toSubring) :
    ∃ c : K, ∃ r ∈ (b.rings (n + 1)).toSubring, a = algebraMap K X.functionField c + d * r := by
  let x : b.V := ⟨a, (b.dominates n).1 ha⟩
  obtain ⟨c, hc, _⟩ := b.residue_constant hp dim x
  let k := algebraMap K X.functionField c
  have mem : k ∈ (b.rings n).toSubring := by
    apply (b.strict.monotone (Nat.zero_le n)).1
    rw [b.initial]
    exact ⟨algebraMap K (X.presheaf.stalk b.center) c,
      (IsScalarTower.algebraMap_apply K (X.presheaf.stalk b.center) X.functionField c).symm⟩
  have small : b.V.valuation (a - k) < 1 := (b.V.valuation_lt_one_iff _).mp hc
  refine ⟨c, _, hd.divides _ ((b.rings n).toSubring.sub_mem ha mem) small, ?_⟩
  rw [mul_div_cancel₀ _ hd.ne]
  exact (add_sub_cancel _ _).symm

/-- After removal of the leading term the error is divisible by the product of two
successive parameters, with the quotient in the second successor stalk. -/
theorem Parameter.cancel_twice (hd : b.Parameter n d) (he : b.Parameter (n + 1) e)
    (hp : 0 < p) (dim : topologicalKrullDim X = 2) {a : X.functionField}
    (ha : a ∈ (b.rings n).toSubring) (small : b.V.valuation a < 1) :
    ∃ c : K, ∃ r ∈ (b.rings (n + 2)).toSubring,
      a - algebraMap K X.functionField c * d = d * e * r := by
  obtain ⟨c, r, hr, eq⟩ := he.expand hp dim (hd.divides a ha small)
  refine ⟨c, r, hr, ?_⟩
  rw [(div_eq_iff hd.ne).mp eq]
  ring

/-- Finite expansions with a fixed exceptional parameter, valid to arbitrary
order once the parameter stabilizes. -/
theorem fixed_parameter_expansion (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i d) (k : ℕ) {a : X.functionField}
    (ha : a ∈ (b.rings n).toSubring) :
    ∃ P : Polynomial K, ∃ r ∈ (b.rings (n + k)).toSubring,
      a = Polynomial.aeval d P + d ^ k * r := by
  induction k with
  | zero => exact ⟨0, a, ha, by simp⟩
  | succ k ih =>
    obtain ⟨P, r, hr, eq⟩ := ih
    obtain ⟨c, t, ht, sub⟩ := (stable (n + k) (Nat.le_add_right _ _)).expand hp dim hr
    refine ⟨P + Polynomial.X ^ k * Polynomial.C c, t, ht, ?_⟩
    rw [eq, sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, pow_succ]
    ring

end ValuedBranch
end Surfaces.Geonormal.Taylor
