/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchUnion
import all Surfaces.Geonormal.BranchValuation
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Surjective

/-! # The completed stalks of a branch dominated by a Noetherian valuation ring -/

public section
open AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Geonormal.Taylor

universe u
variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R]

/-- A local map inducing a surjection on residue fields and extending the maximal
ideal to the whole target maximal ideal induces a surjection on completions. -/
theorem completion_onto [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S] (f : R →+* S)
    (ext : (maximalIdeal R).map f = maximalIdeal S)
    (res : ∀ y : S, ∃ x, f x - y ∈ maximalIdeal S) :
    ∃ φ : AdicCompletion (maximalIdeal R) R →+* AdicCompletion (maximalIdeal S) S,
      Function.Surjective φ ∧ ∀ x, φ (algebraMap R _ x) = algebraMap S _ (f x) := by
  let A := AdicCompletion (maximalIdeal R) R
  let B := AdicCompletion (maximalIdeal S) S
  let i := algebraMap R A
  let j := algebraMap S B
  let _ := f.toAlgebra
  have le : maximalIdeal R ≤ (maximalIdeal S).comap (Algebra.ofId R S) :=
    Ideal.map_le_iff_le_comap.mp ext.le
  let φ : A →+* B := (AdicCompletion.mapₐ (Algebra.ofId R S) le).toRingHom
  have comm (x : R) : φ (i x) = j (f x) := AdicCompletion.mapₐ_of _ le x
  let I := (maximalIdeal R).map i
  have eq : I.map φ = maximalIdeal B := by
    unfold I
    rw [Ideal.map_map, show φ.comp i = j.comp f from RingHom.ext comm,
      ← Ideal.map_map, ext]
    exact AdicCompletion.maximalIdeal_eq_map.symm
  have : IsAdicComplete I A := (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) A).mpr
    (AdicCompletion.isAdicComplete (IsNoetherian.noetherian _))
  have : IsAdicComplete (I.map φ) B := by
    rw [eq, AdicCompletion.maximalIdeal_eq_map]
    exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal S) B).mpr
      (AdicCompletion.isAdicComplete (IsNoetherian.noetherian _))
  refine ⟨φ, surjective_of_mk_map_comp_surjective (I := I) φ ?_, comm⟩
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨c, hc⟩ := (AdicCompletion.residueField_map_bijective S).surjective (residue B y)
  obtain ⟨s, rfl⟩ := residue_surjective c
  obtain ⟨r, hr⟩ := res s
  refine ⟨i r, Ideal.Quotient.eq.mpr ?_⟩
  rw [eq, comm, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hr
  rw [← hc, ← hr, ResidueField.map_residue]

/-- For an injective map from a surface local ring to a DVR, the surjection
on completions has a nonzero prime kernel contracting to zero. -/
theorem completion_prime [IsNoetherianRing R] [IsDomain S] [IsDiscreteValuationRing S]
    (f : R →+* S) (inj : Function.Injective f) (dim : ringKrullDim R = 2)
    (ext : (maximalIdeal R).map f = maximalIdeal S)
    (res : ∀ y : S, ∃ x, f x - y ∈ maximalIdeal S) :
    ∃ φ : AdicCompletion (maximalIdeal R) R →+* AdicCompletion (maximalIdeal S) S,
      Function.Surjective φ ∧ (∀ x, φ (algebraMap R _ x) = algebraMap S _ (f x)) ∧
      (RingHom.ker φ).IsPrime ∧ RingHom.ker φ ≠ ⊥ ∧
      (RingHom.ker φ).comap (algebraMap R _) = ⊥ := by
  obtain ⟨φ, onto, comm⟩ := completion_onto f ext res
  refine ⟨φ, onto, comm, RingHom.ker_isPrime φ, ?_, ?_⟩
  · intro bot
    let e := RingEquiv.ofBijective φ ⟨(RingHom.injective_iff_ker_eq_bot φ).mpr bot, onto⟩
    have eq := ringKrullDim_eq_of_ringEquiv e
    rw [TauCeti.AdicCompletion.ringKrullDim_eq le_rfl,
      TauCeti.AdicCompletion.ringKrullDim_eq le_rfl, dim,
      TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mp
        (inferInstance : IsDiscreteValuationRing S)] at eq
    norm_num at eq
  · apply eq_bot_iff.mpr
    intro x hx
    change φ (algebraMap R _ x) = 0 at hx
    rw [comm] at hx
    apply inj
    rw [map_zero]
    apply AdicCompletion.of_injective (maximalIdeal S) S
    rw [map_zero]
    exact hx

namespace ValuedBranch

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {s : ℕ → PointGerm.{u}} (b : ValuedBranch K X s)

/-- The local subrings in the common function field retain the dimension and
Noetherian property of the singular stalks. -/
theorem chart_dimension (n : ℕ) :
    IsNoetherianRing (b.rings n).toSubring ∧ ringKrullDim (b.rings n).toSubring = 2 := by
  have step := (b.steps n).step
  have real := b.stalks n
  generalize s n = x at real step
  generalize s (n + 1) = y at step
  cases step with
  | @above Y int norm f ft qc dim x hx Z iz nz q fin modif z hz over loc =>
    obtain ⟨e⟩ := (show Nonempty (Y.presheaf.stalk x ≃+* (b.rings n).toSubring) from real)
    have := isNoetherian_of_finiteType f
    let _ : Y.Over (Spec (.of K)) := ⟨f⟩
    have : LocallyOfFiniteType (Y ↘ Spec (.of K)) := ft
    exact ⟨isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective,
      (ringKrullDim_eq_of_ringEquiv e).symm.trans (surface_stalk_dim K dim (hx.isClosed f dim))⟩

/-- Inclusion of the nth chart in the dominating valuation ring. -/
noncomputable def inclusion (n : ℕ) : (b.rings n).toSubring →+* b.V :=
  Subring.inclusion (b.dominates n).1

variable {b} [IsNoetherianRing b.V] {n : ℕ} {t : X.functionField}

/-- On a stable chart the extension of the maximal ideal is the valuation maximal ideal. -/
theorem maximalIdeal_map_inclusion (stable : ∀ i ≥ n, b.Parameter i t) :
    (maximalIdeal (b.rings n).toSubring).map (b.inclusion n) = maximalIdeal b.V := by
  have : IsLocalHom (b.inclusion n) := (b.dominates n).2
  refine le_antisymm (map_maximalIdeal_le _) ?_
  rw [stable_generates stable, Ideal.span_singleton_le_iff_mem]
  let d : (b.rings n).toSubring := ⟨t, (stable n le_rfl).mem⟩
  have hd : d ∈ maximalIdeal (b.rings n).toSubring := by
    rw [← maximalIdeal_comap (b.inclusion n)]
    exact (b.V.valuation_lt_one_iff (b.inclusion n d)).mpr (stable n le_rfl).small
  exact Ideal.mem_map_of_mem (b.inclusion n) hd

variable [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
  [IsAlgClosed K] {p : ℕ} [CharP K p]

omit [IsNoetherianRing b.V] in
theorem residue_onto (b : ValuedBranch K X s) (hp : 0 < p)
    (dim : topologicalKrullDim X = 2) (n : ℕ) :
    ∀ y : b.V, ∃ x, b.inclusion n x - y ∈ maximalIdeal b.V := by
  intro y
  obtain ⟨c, hc, _⟩ := b.residue_constant hp dim y
  have mem : algebraMap K X.functionField c ∈ (b.rings n).toSubring := by
    apply (b.strict.monotone (Nat.zero_le n)).1
    rw [b.initial]
    exact ⟨algebraMap K (X.presheaf.stalk b.center) c,
      (IsScalarTower.algebraMap_apply K (X.presheaf.stalk b.center) X.functionField c).symm⟩
  have h : b.constants c - y ∈ maximalIdeal b.V := by
    rw [← neg_sub]
    exact (maximalIdeal b.V).neg_mem hc
  exact ⟨⟨_, mem⟩, h⟩

/-- Every stable chart maps onto every finite valuation quotient. -/
theorem quotient_onto (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) (k : ℕ) :
    Function.Surjective ((Ideal.Quotient.mk (maximalIdeal b.V ^ k)).comp (b.inclusion n)) := by
  rw [← maximalIdeal_map_inclusion stable]
  apply Ideal.mk_map_pow_comp_surjective
  rw [maximalIdeal_map_inclusion stable]
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, hx⟩ := b.residue_onto hp dim n y
  exact ⟨x, Ideal.Quotient.eq.mpr hx⟩

/-- A stable chart admits a formal curve with prime ideal contracting to zero.
The completed quotient is the completion of the dominating DVR. -/
theorem formal_curve (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) :
    let A := (b.rings n).toSubring
    ∃ φ : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal b.V) b.V,
      Function.Surjective φ ∧ (∀ x, φ (algebraMap A _ x) = algebraMap b.V _ (b.inclusion n x)) ∧
      (RingHom.ker φ).IsPrime ∧ RingHom.ker φ ≠ ⊥ ∧
      (RingHom.ker φ).comap (algebraMap A _) = ⊥ := by
  have := b.isDVR
  obtain ⟨noeth, d⟩ := b.chart_dimension n
  exact completion_prime (b.inclusion n)
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : b.V ↦ z.val) h))
    d (maximalIdeal_map_inclusion stable) (b.residue_onto hp dim n)

end ValuedBranch
end Surfaces.Geonormal.Taylor
