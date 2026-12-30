/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.SingularBranch
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration

/-! # Jacobian obstruction to infinite branches with a common local overring -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Geonormal.Taylor

universe u v
variable {B : Type v} [CommRing B] [IsLocalRing B] {p : ℕ}

/-- In a common local ring, a point blowup writes every old element as a
p-th power plus a multiple of the same exceptional parameter. -/
def ExceptionalFactor (p : ℕ) (S T : Set B) : Prop :=
  ∃ t ∈ T, t ∈ maximalIdeal B ∧ ∀ a ∈ S, ∃ c : B, ∃ b ∈ T, a = c ^ p + t * b

/-- The Jacobian minor of a pair of functions with respect to two derivations. -/
def jacobianPair (D E : Derivation ℤ B B) (a b : B) : B := D a * E b - D b * E a

variable (D E : Derivation ℤ B B)

omit [IsLocalRing B] in
private theorem jacobian_expand [CharP B p] (c e t a b : B) :
    jacobianPair D E (c ^ p + t * a) (e ^ p + t * b) =
      t * (t * jacobianPair D E a b + a * jacobianPair D E t b +
        b * jacobianPair D E a t) := by
  simp only [jacobianPair, map_add, Derivation.leibniz_pow, nsmul_eq_mul,
    CharP.cast_eq_zero B p, zero_mul, zero_add, Derivation.leibniz, smul_eq_mul]
  ring

/-- One transition increases the guaranteed order of all old Jacobians by one. -/
theorem ExceptionalFactor.jacobian_succ [CharP B p] {S T : Set B}
    (step : ExceptionalFactor p S T) {n : ℕ}
    (bound : ∀ a ∈ T, ∀ b ∈ T, jacobianPair D E a b ∈ maximalIdeal B ^ n) :
    ∀ a ∈ S, ∀ b ∈ S, jacobianPair D E a b ∈ maximalIdeal B ^ (n + 1) := by
  obtain ⟨t, ht, mt, fac⟩ := step
  intro x hx y hy
  obtain ⟨c, a, ha, rfl⟩ := fac x hx
  obtain ⟨e, b, hb, rfl⟩ := fac y hy
  rw [jacobian_expand D E, pow_succ']
  apply Ideal.mul_mem_mul mt
  exact Ideal.add_mem _ (Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (bound a ha b hb))
    (Ideal.mul_mem_left _ _ (bound t ht b hb)))
    (Ideal.mul_mem_left _ _ (bound a ha t ht))

/-- A branch of length n forces the initial minors into the n-th maximal ideal power. -/
theorem jacobian_mem_pow [CharP B p] (S : ℕ → Set B) (n : ℕ)
    (steps : ∀ i < n, ExceptionalFactor p (S i) (S (i + 1))) :
    ∀ a ∈ S 0, ∀ b ∈ S 0, jacobianPair D E a b ∈ maximalIdeal B ^ n := by
  induction n generalizing S with
  | zero => simp
  | succ n ih =>
    exact (steps 0 (Nat.zero_lt_succ n)).jacobian_succ D E
      (ih (fun i ↦ S (i + 1)) fun i hi ↦ steps (i + 1) (Nat.succ_lt_succ hi))

/-- Krull intersection forces every initial Jacobian to vanish on an infinite branch. -/
theorem jacobian_eq_zero [IsNoetherianRing B] [CharP B p] (S : ℕ → Set B)
    (steps : ∀ i, ExceptionalFactor p (S i) (S (i + 1)))
    {a b : B} (ha : a ∈ S 0) (hb : b ∈ S 0) : jacobianPair D E a b = 0 := by
  have h : jacobianPair D E a b ∈ ⨅ n : ℕ, maximalIdeal B ^ n :=
    Ideal.mem_iInf.mpr fun n ↦ jacobian_mem_pow D E S n (fun i _ ↦ steps i) a ha b hb
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot] at h

/-- A nonzero minor gives a uniform bound independent of all subsequent centers. -/
theorem jacobian_length_bound [IsNoetherianRing B] [CharP B p] {a b : B}
    (ne : jacobianPair D E a b ≠ 0) :
    ∃ N : ℕ, ∀ (S : ℕ → Set B) (n : ℕ), a ∈ S 0 → b ∈ S 0 →
      (∀ i < n, ExceptionalFactor p (S i) (S (i + 1))) → n < N := by
  have ex : ∃ N : ℕ, jacobianPair D E a b ∉ maximalIdeal B ^ N := by
    by_contra! h
    apply ne
    have mem := Ideal.mem_iInf.mpr h
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
      Ideal.mem_bot] at mem
  obtain ⟨N, hN⟩ := ex
  refine ⟨N, fun S n ha hb steps ↦ lt_of_not_ge fun le ↦ hN ?_⟩
  exact jacobian_mem_pow D E S N (fun i hi ↦ steps i (hi.trans_le le)) a ha b hb

variable {K : Type u} [Field K] {X Z : Scheme.{u}}

/-- The geometric transition together with a local map from the upper stalk to B.
Only the two images inside B have to agree between consecutive charts. -/
inductive BranchStepOver (K : Type u) [Field K] (B : Type v) [CommRing B] [IsLocalRing B] :
    PointGerm.{u} → PointGerm.{u} → Set B → Set B → Prop
  | above {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
      (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f]
      (dim : topologicalKrullDim X = 2) (x : X) (hx : Singular x)
      {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
      (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup) [IsFinite q] [IsModification q]
      (z : Z) (hz : Singular z)
      (over : (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) z = x)
      (g : Z.presheaf.stalk z →+* B) [IsLocalHom g] :
      BranchStepOver K B (pointGerm z) (pointGerm x)
        (Set.range (g.comp ((q ≫ (X.fromSpecResidueField x).ker.blowupToBase).stalkMap z).hom))
        (Set.range g)

variable {u₁ u₂ : PointGerm.{u}} {S T : Set B}

theorem BranchStepOver.step (h : BranchStepOver K B u₁ u₂ S T) : SingularStep K u₁ u₂ := by
  cases h with
  | above f dim x hx q z hz over g => exact singularStep_of_blowup f dim x hx q z hz over

/-- The exceptional parameter generates the extended maximal ideal. Residue constants
can be lifted as p-th powers without choosing compatible coefficient fields. -/
theorem BranchStepOver.factor [IsAlgClosed K] (h : BranchStepOver K B u₁ u₂ S T)
    (hp : 0 < p) : ExceptionalFactor p S T := by
  cases h with
  | @above X int norm f ft qc dim x hx Z iz nz q fin modif z hz over g loc =>
    let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
    let φ := (π.stalkMap z).hom
    let _ : X.Over (Spec (.of K)) := ⟨f⟩
    have : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
    have cl := hx.isClosed f dim
    have cl' : IsClosed {π z} := by rw [show π z = x from over]; exact cl
    obtain ⟨t, ht⟩ := (center_extension_principal x cl q z over).principal
    have mt : t ∈ maximalIdeal (Z.presheaf.stalk z) := by
      apply map_maximalIdeal_le φ
      rw [show (maximalIdeal (X.presheaf.stalk (π z))).map φ = Ideal.span {t} from ht]
      exact Ideal.subset_span (Set.mem_singleton t)
    refine ⟨g t, ⟨t, rfl⟩, map_maximalIdeal_le g (Ideal.mem_map_of_mem g mt), ?_⟩
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := closed_residue_lift K cl' a
    obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp
    have mem := Ideal.mem_map_of_mem φ hc
    rw [show (maximalIdeal (X.presheaf.stalk (π z))).map φ = Ideal.span {t} from ht] at mem
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp mem
    rw [map_sub, map_pow, map_pow, sub_eq_iff_eq_add] at hb
    refine ⟨g (φ (algebraMap K (X.presheaf.stalk (π z)) d)), g b, ⟨b, rfl⟩, ?_⟩
    change g (φ a) = _
    rw [hb, map_add, map_mul, map_pow, add_comm]

variable [IsAlgClosed K] [IsNoetherianRing B] [CharP B p]

/-- In positive characteristic a fixed nonzero Jacobian in a common local ring
bounds the length of every compatible sequence of singular successors. -/
theorem branch_length_bound (K : Type u) [Field K] [IsAlgClosed K] (hp : 0 < p)
    {a b : B} (ne : jacobianPair D E a b ≠ 0) :
    ∃ N : ℕ, ∀ (g : ℕ → PointGerm.{u}) (A : ℕ → Set B) (n : ℕ),
      a ∈ A 0 → b ∈ A 0 →
      (∀ i < n, BranchStepOver K B (g (i + 1)) (g i) (A i) (A (i + 1))) → n < N := by
  obtain ⟨N, bound⟩ := jacobian_length_bound (p := p) D E ne
  exact ⟨N, fun _ A n ha hb steps ↦
    bound A n ha hb fun i hi ↦ (steps i hi).factor hp⟩

/-- On an infinite branch every pair of derivations of a common Noetherian local
ring has zero Jacobian on the image of the starting stalk. -/
theorem infinite_branch_jacobian_zero (hp : 0 < p) (g : ℕ → PointGerm.{u}) (A : ℕ → Set B)
    (steps : ∀ i, BranchStepOver K B (g (i + 1)) (g i) (A i) (A (i + 1)))
    {a b : B} (ha : a ∈ A 0) (hb : b ∈ A 0) : jacobianPair D E a b = 0 :=
  jacobian_eq_zero D E A (fun i ↦ (steps i).factor hp) ha hb

end Surfaces.Geonormal.Taylor
