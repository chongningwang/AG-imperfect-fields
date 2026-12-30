/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Complete
public import Ramification.Formula
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Lemma 2.5 for the integral closures in a normal splitting field -/

@[expose] public section
noncomputable section

open Module

namespace Ramification.Dedekind

section
variable (O F E L : Type*) [CommRing O] [Field F] [Field E] [Field L]
  [Algebra O F] [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
  [IsScalarTower O F E] [IsScalarTower O F L]

/-- Restrict each field embedding to the corresponding rings of integers. -/
def integralEmbeddings (i : E →ₐ[F] L) : integralClosure O E →ₐ[O] integralClosure O L :=
  (i.restrictScalars O).mapIntegralClosure

variable [Algebra E L] [IsScalarTower F E L] [Normal F L]

private def lift (i : E →ₐ[F] L) : L ≃ₐ[F] L :=
  AlgEquiv.ofBijective (i.liftNormal L) (AlgHom.normal_bijective F L L _)

private theorem lift_apply (i : E →ₐ[F] L) (x : E) :
    lift F E L i (algebraMap E L x) = i x := i.liftNormal_commutes L x

theorem orbit (θ : integralClosure O E) (i j : E →ₐ[F] L) :
    ∃ e : Equiv.Perm (E →ₐ[F] L), ∃ τ : integralClosure O L ≃+* integralClosure O L,
      e i = j ∧ ∀ k, integralEmbeddings O F E L (e k) θ = τ (integralEmbeddings O F E L k θ) := by
  let g := (lift F E L i).symm.trans (lift F E L j)
  refine ⟨(AlgEquiv.refl : E ≃ₐ[F] E).arrowCongr g,
    (g.restrictScalars O).mapIntegralClosure.toRingEquiv, ?_, fun _ ↦ rfl⟩
  ext a
  change lift F E L j ((lift F E L i).symm (i a)) = j a
  rw [← lift_apply F E L i a, AlgEquiv.symm_apply_apply, lift_apply]

variable [IsDomain O] [IsFractionRing O F] [FiniteDimensional F E]

omit [Algebra E L] [IsScalarTower F E L] [Normal F L] in
theorem integralEmbeddings_injective : Function.Injective (integralEmbeddings O F E L) := by
  let : IsFractionRing (integralClosure O E) E :=
    integralClosure.isFractionRing_of_finite_extension F E
  intro i j h
  have he : i.toRingHom = j.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := integralClosure O E)
    intro a
    exact congrArg (fun f : integralClosure O E →ₐ[O] integralClosure O L ↦ (f a : L)) h
  ext a
  exact DFunLike.congr_fun he a

variable [Algebra.IsSeparable F E]

theorem card_embeddings : Fintype.card (E →ₐ[F] L) = finrank F E := by
  apply AlgHom.card_of_splits
  intro x
  let i := IsScalarTower.toAlgHom F E L
  rw [← minpoly.algHom_eq i i.injective x]
  exact Normal.splits inferInstance _

variable [IsDiscreteValuationRing (integralClosure O L)]

omit [Algebra.IsSeparable F E] in
/-- Lemma 2.5. The only valuation hypothesis needed here is that the integral
closure in the normal splitting field is a DVR. -/
theorem rank_factorization {θ : integralClosure O E} (hθ : Algebra.adjoin O {θ} = ⊤) :
    Formula (fun i ↦ integralEmbeddings O F E L i θ)
      (LinearMap.range (embedding (integralEmbeddings O F E L)).toLinearMap) := by
  let : Nonempty (E →ₐ[F] L) := ⟨IsScalarTower.toAlgHom F E L⟩
  exact embedding_formula (integralEmbeddings_injective O F E L) hθ
    (transitive_of_orbit (orbit O F E L θ))

theorem embedding_injective [IsDiscreteValuationRing O]
    {θ : integralClosure O E} (hθ : Algebra.adjoin O {θ} = ⊤) :
    Function.Injective (embedding (integralEmbeddings O F E L)) := by
  let : IsFractionRing (integralClosure O E) E :=
    integralClosure.isFractionRing_of_finite_extension F E
  let := IsIntegralClosure.finite O F E (integralClosure O E)
  let : IsTorsionFree O E := IsTorsionFree.trans F
  let := IsIntegralClosure.module_free O F E (integralClosure O E)
  apply (rank_factorization O F E L hθ).injective
  rw [card_embeddings, IsFractionRing.finrank_eq O F (integralClosure O E) E]

end

universe u

/-- Lemma 2.5 over a complete DVR. Here O is the valuation ring of F, and the two
rings of integers are its integral closures in E and L. -/
theorem rank_factorization_complete (O : Type u) (F E : Type*) (L : Type u)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [Field F] [Field E] [Field L] [Algebra O F] [IsFractionRing O F]
    [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
    [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F L] [Normal F L] [Algebra.IsSeparable F L]
    {θ : integralClosure O E} (hθ : Algebra.adjoin O {θ} = ⊤) :
    let := integralClosure_dvr O F L
    let σ := integralEmbeddings O F E L
    Fintype.card (E →ₐ[F] L) = finrank F E ∧ Function.Injective (embedding σ) ∧
      Formula (fun i ↦ σ i θ) (LinearMap.range (embedding σ).toLinearMap) := by
  let := integralClosure_dvr O F L
  exact ⟨card_embeddings F E L, embedding_injective O F E L hθ, rank_factorization O F E L hθ⟩

end Ramification.Dedekind
