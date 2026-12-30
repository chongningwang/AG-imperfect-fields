/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Composition

/-! # Scalar and direct-sum rules for weighted rank (Remark 2.2) -/

@[expose] public section
noncomputable section

open Module TensorProduct IsLocalRing IsDiscreteValuationRing

namespace Ramification.DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {M N P Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

open Polynomial

theorem weightedRank_scalar {c : R} (hc : c ≠ 0) (t : ℝ) :
    weightedRank (LinearMap.mulLeft R c) t = Real.exp (-t * ((addVal R c).toNat : ℝ)) := by
  let f := LinearMap.mulLeft R c
  let b := Basis.singleton (Fin 1) R
  have hf : Function.Injective f := mul_right_injective₀ hc
  let s : Basis.SmithNormalForm (LinearMap.range f) (Fin 1) 1 :=
    { bM := b
      bN := b.map (LinearEquiv.ofInjective f hf)
      f := Function.Embedding.refl _
      a := fun _ ↦ c
      snf := by
        intro i
        rw [Basis.map_apply, LinearEquiv.ofInjective_apply]
        rfl }
  rw [weightedRank_smith f s]
  unfold Ramification.weightedRank
  rw [Fin.sum_univ_one]
  rfl

/-- Combine rectangular Smith presentations, including blocks of rank zero. -/
def smithProd {E : Submodule R N} {F : Submodule R Q} {ι κ : Type*} {r d : ℕ}
    (s : Basis.SmithNormalForm E ι r) (u : Basis.SmithNormalForm F κ d) :
    Basis.SmithNormalForm (E.prod F) (ι ⊕ κ) (r + d) where
  bM := s.bM.prod u.bM
  bN := ((s.bN.prod u.bN).map (E.prodEquiv F).symm).reindex finSumFinEquiv
  f := finSumFinEquiv.symm.toEmbedding.trans (s.f.sumMap u.f)
  a i := Sum.elim s.a u.a (finSumFinEquiv.symm i)
  snf i := by
    rw [Basis.reindex_apply, Basis.map_apply, Submodule.prodEquiv_symm_apply_coe,
      Basis.prod_apply, Basis.prod_apply]
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    cases finSumFinEquiv.symm i with
    | inl j =>
      change ((s.bN j : N), (0 : Q)) = s.a j • (s.bM (s.f j), (0 : Q))
      simp [s.snf]
    | inr j =>
      change ((0 : N), (u.bN j : Q)) = u.a j • ((0 : N), u.bM (u.f j))
      simp [u.snf]

variable [Free R N] [Module.Finite R N] [Free R Q] [Module.Finite R Q]

theorem hilbertPolynomial_prod (E : Submodule R N) (F : Submodule R Q) :
    hilbertPolynomial (E.prod F) = hilbertPolynomial E + hilbertPolynomial F := by
  obtain ⟨r, s⟩ := E.smithNormalForm (Module.finBasis R N)
  obtain ⟨d, u⟩ := F.smithNormalForm (Module.finBasis R Q)
  rw [hilbertPolynomial_smith (smithProd s u), hilbertPolynomial_smith s,
    hilbertPolynomial_smith u, ← (finSumFinEquiv (m := r) (n := d)).sum_comp,
    Fintype.sum_sum_type]
  simp [exponent, smithProd]

theorem weightedRank_prodMap (φ : M →ₗ[R] N) (ψ : P →ₗ[R] Q) (t : ℝ) :
    weightedRank (φ.prodMap ψ) t = weightedRank φ t + weightedRank ψ t := by
  rw [weightedRank, LinearMap.range_prodMap, hilbertPolynomial_prod, eval₂_add]
  rfl

end Ramification.DVR
