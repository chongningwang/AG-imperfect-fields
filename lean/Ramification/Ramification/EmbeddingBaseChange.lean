/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EmbeddingLength
public import Ramification.BaseChange
public import Mathlib.RingTheory.TensorProduct.Pi

/-! # Base change of the Dedekind embedding -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open scoped TensorProduct

namespace Ramification

/-- A change of coordinates carries a Smith presentation to one with the same diagonal. -/
theorem DVR.hilbertPolynomial_map_equiv {R M N : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Free R N] [Module.Finite R N]
    (U : Submodule R M) (e : M ≃ₗ[R] N) :
    DVR.hilbertPolynomial (U.map e.toLinearMap) = DVR.hilbertPolynomial U := by
  obtain ⟨r, s⟩ := U.smithNormalForm (finBasis R M)
  let t : Basis.SmithNormalForm (U.map e.toLinearMap) _ r :=
    { bM := s.bM.map e
      bN := s.bN.map (U.equivMapOfInjective e.toLinearMap e.injective)
      f := s.f
      a := s.a
      snf := fun i ↦ by
        rw [Basis.map_apply, Basis.map_apply]
        change e (s.bN i) = s.a i • e (s.bM (s.f i))
        rw [s.snf, map_smul] }
  rw [DVR.hilbertPolynomial_smith t, DVR.hilbertPolynomial_smith s]
  rfl

namespace Dedekind

variable {O S R T ι κ : Type*} [CommRing O] [CommRing S] [CommRing R] [CommRing T]
  [Algebra O S] [Algebra O R] [Algebra O T] [Algebra R T] [IsScalarTower O R T]
  [IsDomain R] [IsDiscreteValuationRing R] [IsDomain T] [IsDiscreteValuationRing T]
  [Finite ι] [Finite κ] (σ : ι → S →ₐ[O] R) (τ : κ → S →ₐ[O] T)

/-- Extending the splitting ring and reindexing the embeddings gives the same
loss when the normalization scales are compatible. -/
theorem scaledLoss_embedding_baseChange [IsLocalHom (algebraMap R T)] [FaithfulSMul R T]
    (e : ι ≃ κ) (he : ∀ i x, τ (e i) x = algebraMap R T (σ i x)) {c d : ℝ}
    (hc : ((maximalIdeal T).ramificationIdx R : ℝ) * d = c) :
    DVR.scaledLoss (embedding τ).toLinearMap d = DVR.scaledLoss (embedding σ).toLinearMap c := by
  classical
  let _ := Fintype.ofFinite ι
  let f := (embedding σ).toLinearMap.baseChange T
  let g := (embedding τ).toLinearMap
  let a := (Algebra.TensorProduct.cancelBaseChange O R T T S).toLinearEquiv
  let b := (Algebra.TensorProduct.piScalarRight R T T ι).toLinearEquiv.trans
    (LinearEquiv.funCongrLeft T T e.symm)
  have h : b.toLinearMap.comp f = g.comp a.toLinearMap := by
    ext x j
    change (Algebra.TensorProduct.piScalarRight R T T ι
      (f (1 ⊗ₜ[R] (1 ⊗ₜ[O] x)))) (e.symm j) =
      embedding τ (Algebra.TensorProduct.cancelBaseChange O R T T S (1 ⊗ₜ[R] (1 ⊗ₜ[O] x))) j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp [f, Algebra.TensorProduct.cancelBaseChange_tmul, he, Algebra.smul_def]
  have hr : LinearMap.range g = (LinearMap.range f).map b.toLinearMap := by
    rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ a.range]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  funext t
  rw [← DVR.scaledLoss_baseChange T _ (FaithfulSMul.algebraMap_injective R T) hπ
    (c' := d) (by
      rw [TauCeti.IsDiscreteValuationRing.addVal_algebraMap,
        IsDiscreteValuationRing.addVal_uniformizer hπ, nsmul_eq_mul, mul_one, ENat.toNat_natCast]
      exact hc)]
  change DVR.scaledLoss g d t = DVR.scaledLoss f d t
  unfold DVR.scaledLoss DVR.loss DVR.weightedRank
  rw [hr, DVR.hilbertPolynomial_map_equiv]

end Dedekind

end Ramification
