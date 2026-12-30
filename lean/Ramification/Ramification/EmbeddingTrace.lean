/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Galois
public import Curves.DualLength
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! # The trace matrix of the Dedekind embedding -/

@[expose] public section
noncomputable section

open Module Algebra Matrix

namespace Ramification.Dedekind

section Fields

variable (F E L : Type*) [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] [Normal F L]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- A normal extension containing the separable extension already contains every
conjugate needed for the trace formula. -/
theorem trace_sum (x : E) :
    algebraMap F L (trace F E x) = ∑ i : E →ₐ[F] L, i x := by
  let K := AlgebraicClosure F
  let j : L →ₐ[F] K := IsAlgClosed.lift
  let f (i : E →ₐ[F] L) := j.comp i
  have hi : Function.Injective f := by
    intro i i' h
    ext a
    exact j.injective (DFunLike.congr_fun h a)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, (card_embeddings F E L).trans (AlgHom.card F E K).symm⟩)
  apply (show Function.Injective j from j.injective)
  rw [j.commutes, trace_eq_sum_embeddings K, map_sum]
  exact (e.sum_comp (fun i ↦ i x)).symm

end Fields

section Integral

variable (O F E L : Type*) [CommRing O] [Field F] [Field E] [Field L]
  [Algebra O F] [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
  [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]
  [Normal F L] [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- The trace of an integral element is the sum of the integral embeddings. -/
theorem integral_trace_sum (x : integralClosure O E) :
    algebraMap O (integralClosure O L) (trace O (integralClosure O E) x) =
      ∑ i : E →ₐ[F] L, integralEmbeddings O F E L i x := by
  have := IsIntegralClosure.finite O F E (integralClosure O E)
  have := IsIntegralClosure.isDedekindDomain O F E (integralClosure O E)
  have : IsTorsionFree O E := IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E (integralClosure O E)
  apply Subtype.ext
  change algebraMap O L _ = algebraMap (integralClosure O L) L _
  rw [map_sum, IsScalarTower.algebraMap_apply O F L, ← intTrace_eq_trace,
    algebraMap_intTrace (L := E), trace_sum F E L]
  rfl

end Integral

section Matrix

variable {O S R ι : Type*} [CommRing O] [CommRing S] [CommRing R]
  [Algebra O S] [Algebra O R] [Fintype ι] [DecidableEq ι]
  (σ : ι → S →ₐ[O] R) (b : Basis ι O S)

/-- The rows of the embedding matrix are the conjugates of the integral basis. -/
def embeddingMatrix : Matrix ι ι R :=
  LinearMap.toMatrix (b.baseChange R) (Pi.basisFun R ι) (embedding σ).toLinearMap

theorem embeddingMatrix_apply (i j : ι) : embeddingMatrix σ b i j = σ i (b j) := by
  rw [embeddingMatrix, LinearMap.toMatrix_apply, Pi.basisFun_repr, Basis.baseChange_apply]
  exact (embedding_tmul σ 1 (b j) i).trans (one_mul _)

variable (hσ : ∀ x, algebraMap O R (trace O S x) = ∑ i, σ i x)

include hσ in
/-- The trace pairing is the pullback of the dot product under the embedding. -/
theorem trace_gram :
    (traceMatrix O b).map (algebraMap O R) = (embeddingMatrix σ b)ᵀ * embeddingMatrix σ b := by
  ext i j
  simp only [Matrix.map_apply, traceMatrix_apply, traceForm_apply, hσ, map_mul,
    Matrix.mul_apply, Matrix.transpose_apply, embeddingMatrix_apply]

include hσ in
theorem discr_eq_det_sq : algebraMap O R (discr O b) = (embeddingMatrix σ b).det ^ 2 := by
  rw [discr_def, RingHom.map_det, RingHom.mapMatrix_apply, trace_gram σ b hσ,
    Matrix.det_mul, Matrix.det_transpose, sq]

end Matrix

end Ramification.Dedekind
