/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchTransform
import Surfaces.Geonormal.PuncturedCotangent
import all Surfaces.Geonormal.BranchValuation
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Pow

/-! # Differential generators on completed charts in positive characteristic -/

public section
open IsLocalRing KaehlerDifferential TensorProduct
namespace Surfaces.Geonormal.Taylor

universe u
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B]

/-- A finite intermediate algebra containing generators of the maximal ideal
and covering the residue field exhausts the target by successive approximation. -/
private theorem exhaust [IsPrecomplete (maximalIdeal A) A] [Algebra A B]
    (C : Subalgebra A B) [Module.Finite A C]
    (small : ∀ a ∈ maximalIdeal A, algebraMap A B a ∈ maximalIdeal B)
    (power : ∀ b ∈ maximalIdeal B, ∃ k : ℕ, ∃ a ∈ maximalIdeal A, algebraMap A B a = b ^ k)
    (res : ∀ b : B, ∃ a, algebraMap A B a - b ∈ maximalIdeal B)
    {s : Set B} (gen : Ideal.span s = maximalIdeal B) (sub : s ⊆ C) :
    ∀ b : B, b ∈ C := by
  let f := C.val.toRingHom
  let J := (maximalIdeal B).comap f
  let I := (maximalIdeal A).map (algebraMap A C)
  have eq : J.map f = maximalIdeal B := by
    refine le_antisymm Ideal.map_comap_le ?_
    rw [← gen, Ideal.span_le]
    intro x hx
    have h : (⟨x, sub hx⟩ : C) ∈ J := show x ∈ maximalIdeal B from
      gen ▸ Ideal.subset_span hx
    exact Ideal.mem_map_of_mem f h
  have : IsNoetherianRing C := IsNoetherianRing.of_finite A C
  have le : J ≤ I.radical := by
    intro x hx
    obtain ⟨k, a, ha, e⟩ := power (f x) hx
    refine ⟨k, ?_⟩
    have he : x ^ k = algebraMap A C a := Subtype.ext e.symm
    rw [he]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg le J.fg_of_isNoetherianRing
  have : IsPrecomplete (maximalIdeal A) C := IsPrecomplete.of_finite _ _
  have : IsPrecomplete I C := IsPrecomplete.map_algebraMap_iff.mpr inferInstance
  have : IsPrecomplete J C := IsPrecomplete.of_pow_le_of_pow_le (l := 1) hk (by
    rw [pow_one]
    exact Ideal.map_le_iff_le_comap.mpr (fun a ha ↦ small a ha))
  have : IsHausdorff (J.map f) B := by rw [eq]; infer_instance
  have onto : Function.Surjective f := by
    apply surjective_of_mk_map_comp_surjective (I := J)
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := res b
    refine ⟨algebraMap A C a, Ideal.Quotient.eq.mpr ?_⟩
    rw [eq]
    exact ha
  intro b
  obtain ⟨x, rfl⟩ := onto b
  exact x.property

variable {p : ℕ} [Fact p.Prime]

/-- In a complete local ring with perfect residue field, maximal ideal
generators and p-th powers generate the whole ring algebraically. -/
theorem frobenius_induction [IsPrecomplete (maximalIdeal B) B] [CharP B p]
    (res : ∀ b : B, ∃ a : B, a ^ p - b ∈ maximalIdeal B)
    {s : Set B} (fin : s.Finite) (gen : Ideal.span s = maximalIdeal B)
    (P : B → Prop) (base : ∀ b ∈ s, P b) (pow : ∀ b, P (b ^ p))
    (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ x y, P x → P y → P (x * y))
    (b : B) : P b := by
  let _ : Algebra B B := (frobenius B p).toAlgebra
  let C := Algebra.adjoin B s
  have pos := (Fact.out : p.Prime).pos
  have : Module.Finite B C := Algebra.finite_adjoin_of_finite_of_isIntegral fin
    (fun x _ ↦ IsIntegral.of_pow pos (isIntegral_algebraMap (R := B) (A := B) (x := x)))
  have hb : b ∈ C := exhaust C (fun _ ha ↦ Ideal.pow_mem_of_mem _ ha _ pos)
    (fun x hx ↦ ⟨p, x, hx, rfl⟩) res gen Algebra.subset_adjoin b
  exact Algebra.adjoin_induction (p := fun x _ ↦ P x) base pow
    (fun x y _ _ ↦ add x y) (fun x y _ _ ↦ mul x y) hb

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [Fact p.Prime] in
/-- Lift p-th roots modulo the maximal ideal through completion. -/
theorem hat_frobenius_residue (res : ∀ b : R, ∃ a : R, a ^ p - b ∈ maximalIdeal R)
    (x : Hat R) : ∃ y : Hat R, y ^ p - x ∈ maximalIdeal (Hat R) := by
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (maximalIdeal R).fg_of_isNoetherianRing 1 x
  rw [pow_one] at ha
  obtain ⟨b, hb⟩ := res a
  refine ⟨algebraMap R _ b, ?_⟩
  rw [AdicCompletion.maximalIdeal_eq_map]
  have h := Ideal.mem_map_of_mem (algebraMap R (Hat R)) hb
  rw [map_sub, map_pow] at h
  simpa only [sub_sub_sub_cancel_right] using Ideal.sub_mem _ h ha

/-- Differentials of elements of the original ring generate the differentials
of its completion, even with no continuity condition on derivations. -/
theorem hat_differential_onto (K : Type u) [CommRing K] [Algebra K R]
    [CharP R p]
    (res : ∀ b : R, ∃ a : R, a ^ p - b ∈ maximalIdeal R) :
    Function.Surjective (mapBaseChange K R (Hat R)) := by
  let f := mapBaseChange K R (Hat R)
  have : CharP (Hat R) p := charP_of_injective_ringHom (f := algebraMap R (Hat R))
    (AdicCompletion.of_injective (maximalIdeal R) R) p
  have : IsAdicComplete (maximalIdeal (Hat R)) (Hat R) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) (Hat R)).mpr
      (AdicCompletion.isAdicComplete (IsNoetherian.noetherian _))
  obtain ⟨s, hs⟩ := (maximalIdeal R).fg_of_isNoetherianRing
  let i := algebraMap R (Hat R)
  have gen : Ideal.span (i '' (s : Set R)) = maximalIdeal (Hat R) := by
    rw [← Ideal.map_span, hs, AdicCompletion.maximalIdeal_eq_map]
  apply LinearMap.range_eq_top.mp
  rw [← top_le_iff, ← span_range_derivation K (Hat R), Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  apply frobenius_induction (hat_frobenius_residue res) (s.finite_toSet.image i) gen
    (fun a ↦ D K (Hat R) a ∈ LinearMap.range f) _ _ _ _ x
  · rintro _ ⟨r, _, rfl⟩
    refine ⟨1 ⊗ₜ[R] D K R r, ?_⟩
    simp [f, i]
  · intro b
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (Hat R), CharP.cast_eq_zero, zero_smul]
    exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro a b ha hb
    rw [Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)

private theorem hat_field_rank (K F : Type u) [Field K] [PerfectField K] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsFractionRing R F] [IsScalarTower K R F]
    [Algebra.EssFiniteType K F] [CharP R p]
    (res : ∀ b : R, ∃ a : R, a ^ p - b ∈ maximalIdeal R)
    (L : Type u) [Field L] [Algebra R L] [Algebra F L] [Algebra (Hat R) L]
    [IsScalarTower R F L] [IsScalarTower R (Hat R) L] :
    Module.rank L (L ⊗[Hat R] KaehlerDifferential K (Hat R)) ≤ Algebra.trdeg K F := by
  let g := AlgebraTensorModule.lTensor L L (mapBaseChange K R (Hat R))
  have onto : Function.Surjective g :=
    LinearMap.lTensor_surjective L (hat_differential_onto K res)
  have et := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors R)
  let e := (isBaseChange_of_formallyEtale K R F).equiv
  let d := AlgebraTensorModule.cancelBaseChange R F L L (KaehlerDifferential K R)
  let c := AlgebraTensorModule.cancelBaseChange R (Hat R) L L (KaehlerDifferential K R)
  refine (LinearMap.rank_le_of_surjective g onto).trans ?_
  rw [c.rank_eq, (d.symm.trans (AlgebraTensorModule.congr (LinearEquiv.refl _ _) e)).rank_eq,
    Module.rank_baseChange, Cardinal.lift_id]
  exact differential_rank_le_trdeg K F

/-- At primes contracting to zero, the rank on the completed chart is bounded
by the transcendence degree of the original function field. -/
theorem hat_generic_rank (K F : Type u) [Field K] [PerfectField K] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsFractionRing R F] [IsScalarTower K R F]
    [Algebra.EssFiniteType K F] [CharP R p]
    (res : ∀ b : R, ∃ a : R, a ^ p - b ∈ maximalIdeal R)
    (P : Ideal (Hat R)) [P.IsPrime] (zero : P.comap (algebraMap R _) = ⊥) :
    Module.rank P.ResidueField (P.ResidueField ⊗[Hat R] KaehlerDifferential K (Hat R)) ≤
      Algebra.trdeg K F := by
  let L := P.ResidueField
  let _ : Algebra R L := ((algebraMap (Hat R) L).comp (algebraMap R (Hat R))).toAlgebra
  have : IsScalarTower R (Hat R) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have inj : Function.Injective (algebraMap R L) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    change RingHom.ker ((algebraMap (Hat R) L).comp (algebraMap R _)) = ⊥
    change (RingHom.ker (algebraMap (Hat R) P.ResidueField)).comap (algebraMap R _) = ⊥
    rw [Ideal.ker_algebraMap_residueField, zero]
  let _ : Algebra F L := (IsFractionRing.lift (K := F) inj).toAlgebra
  have : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsFractionRing.lift_algebraMap (K := F) inj a).symm
  exact hat_field_rank K F res L

open AlgebraicGeometry TauCeti.AlgebraicGeometry IntermediateField

variable {K : Type u} [Field K] [IsAlgClosed K] [CharP K p]
  {X : Scheme.{u}} [IsIntegral X]

/-- The rank bound transfers to any copy of the closed surface stalk. -/
theorem surface_hat_rank (K : Type u) [Field K] [IsAlgClosed K] [CharP K p]
    [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (dim : topologicalKrullDim X = 2) {x : X} (closed : IsClosed ({x} : Set X))
    (e : X.presheaf.stalk x ≃+* R) (P : Ideal (Hat R)) [P.IsPrime]
    (zero : P.comap (algebraMap R _) = ⊥) :
    ∃ _ : Algebra K R,
      Module.rank P.ResidueField (P.ResidueField ⊗[Hat R] KaehlerDifferential K (Hat R)) ≤ 2 := by
  let A := X.presheaf.stalk x
  let _ : Algebra K R := (e.toRingHom.comp (algebraMap K A)).toAlgebra
  let _ : Algebra R X.functionField :=
    ((algebraMap A X.functionField).comp e.symm.toRingHom).toAlgebra
  have : IsFractionRing R X.functionField := IsFractionRing.of_ringEquiv_left e.symm fun _ ↦ rfl
  have : IsScalarTower K R X.functionField := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change _ = algebraMap A X.functionField (e.symm (e (algebraMap K A c)))
    rw [e.symm_apply_apply, ← IsScalarTower.algebraMap_apply]
  have := charP_of_injective_ringHom (algebraMap K R).injective p
  have res (b : R) : ∃ a : R, a ^ p - b ∈ maximalIdeal R := by
    obtain ⟨c, hc⟩ := closed_residue_lift K closed (e.symm b)
    obtain ⟨d, rfl⟩ := surjective_frobenius K p c
    refine ⟨e (algebraMap K A d), ?_⟩
    have h := Ideal.mem_map_of_mem e.toRingHom hc
    rw [map_maximalIdeal_of_surjective e.toRingHom e.surjective] at h
    change e (e.symm b - algebraMap K A (d ^ p)) ∈ maximalIdeal R at h
    rw [map_sub, e.apply_symm_apply, map_pow, map_pow] at h
    simpa only [neg_sub] using (maximalIdeal R).neg_mem h
  refine ⟨inferInstance, (hat_generic_rank K X.functionField res P zero).trans ?_⟩
  rw [topologicalKrullDim_eq_toNat_trdeg_functionField K] at dim
  rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 K X.functionField)]
  exact_mod_cast dim.le

omit [Fact p.Prime] in
/-- The differential fiber at the generic point of a stable formal curve
has rank at most two over the residue field of the curve prime. -/
theorem ValuedBranch.curve_rank [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {s : ℕ → PointGerm.{u}} {b : ValuedBranch K X s} [IsNoetherianRing b.V]
    {n : ℕ} {t : X.functionField} (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) :
    let P := b.curveIdeal n
    ∃ (_ : P.IsPrime) (_ : Algebra K (b.rings n).toSubring),
      Module.rank P.ResidueField (P.ResidueField ⊗[Hat (b.rings n).toSubring]
        KaehlerDifferential K (Hat (b.rings n).toSubring)) ≤ 2 := by
  obtain ⟨_, prime, _, zero⟩ := ValuedBranch.curve_properties hp dim stable
  refine ⟨prime, ?_⟩
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right (by omega)⟩
  have := (b.chart_dimension n).1
  have step := (b.steps n).step
  have real := b.stalks n
  generalize s n = x at real step
  generalize s (n + 1) = y at step
  cases step with
  | @above Y int norm f ft qc d x hx Z iz nz q fin modif z hz over loc =>
    obtain ⟨e⟩ := (show Nonempty (Y.presheaf.stalk x ≃+* (b.rings n).toSubring) from real)
    let _ : Y.Over (Spec (.of K)) := ⟨f⟩
    have : LocallyOfFiniteType (Y ↘ Spec (.of K)) := ft
    exact surface_hat_rank K d (hx.isClosed f d) e _ zero

omit [Fact p.Prime] in
/-- The same bound in the local ring at the formal curve prime, where
the conormal sequence can be applied to the residue field map. -/
theorem ValuedBranch.curve_local_rank [X.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {s : ℕ → PointGerm.{u}} {b : ValuedBranch K X s} [IsNoetherianRing b.V]
    {n : ℕ} {t : X.functionField} (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (stable : ∀ i ≥ n, b.Parameter i t) :
    let P := b.curveIdeal n
    ∃ (_ : P.IsPrime) (_ : Algebra K (b.rings n).toSubring),
      Module.rank P.ResidueField (P.ResidueField ⊗[Localization.AtPrime P]
        KaehlerDifferential K (Localization.AtPrime P)) ≤ 2 := by
  obtain ⟨prime, alg, bound⟩ := ValuedBranch.curve_rank hp dim stable
  refine ⟨prime, alg, ?_⟩
  rw [← localized_fiber_rank]
  exact bound

end Surfaces.Geonormal.Taylor
