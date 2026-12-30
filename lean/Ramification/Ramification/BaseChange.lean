/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Definition

/-! # Change of DVR in Definition 2.1

After scalar extension the Smith entries are the images of the old entries. If the
uniformizer acquires normalized order `e`, all exponents are multiplied by `e`.
-/

@[expose] public section
noncomputable section

open Module TensorProduct IsDiscreteValuationRing Polynomial

namespace Ramification.DVR

variable {R N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup N] [Module R N] (S : Type*) [CommRing S] [IsDomain S]
  [IsDiscreteValuationRing S] [Algebra R S]

/-- A Smith presentation extends along a flat scalar extension. -/
def smithBaseChange [Module.Flat R S] {E : Submodule R N} {ι : Type*} {r : ℕ}
    (s : Basis.SmithNormalForm E ι r) : Basis.SmithNormalForm (E.baseChange S) ι r where
  bM := s.bM.baseChange S
  bN := (s.bN.baseChange S).map (Submodule.toBaseChange.toLinearEquiv S E)
  f := s.f
  a i := algebraMap R S (s.a i)
  snf i := by
    rw [Basis.map_apply, Basis.baseChange_apply, Submodule.toBaseChange.toLinearEquiv_apply,
      Submodule.coe_toBaseChange_tmul, s.snf, Basis.baseChange_apply, ← smul_tmul,
      Algebra.smul_def, smul_tmul', smul_eq_mul]

/-- The normalized order in the extension multiplies by the order of the old uniformizer. -/
theorem order_baseChange {π : R} (hπ : Irreducible π) {x : R} (hx : x ≠ 0) :
    (addVal S (algebraMap R S x)).toNat =
      (addVal R x).toNat * (addVal S (algebraMap R S π)).toNat := by
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hπ
  rw [addVal_def' u hπ, map_mul, map_pow, addVal_mul,
    addVal_eq_zero_iff.mpr (u.isUnit.map _), zero_add, addVal_pow, nsmul_eq_mul]
  simp

variable {M : Type*} [AddCommGroup M] [Module R M] [Free R N] [Module.Finite R N]
  (φ : M →ₗ[R] N)

theorem weightedRank_baseChange (hinj : Function.Injective (algebraMap R S))
    {π : R} (hπ : Irreducible π) (t : ℝ) :
    weightedRank (φ.baseChange S) t =
      weightedRank φ (((addVal S (algebraMap R S π)).toNat : ℝ) * t) := by
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  rw [weightedRank, range_baseChange, hilbertPolynomial_smith (smithBaseChange S s),
    eval₂_finsetSum, weightedRank_smith φ s]
  unfold Ramification.weightedRank
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_X_pow, ← Real.exp_natCast_mul]
  have he : exponent (smithBaseChange S s) i =
      exponent s i * (addVal S (algebraMap R S π)).toNat :=
    order_baseChange S hπ (diagonal_ne_zero s i)
  rw [he, Nat.cast_mul]
  congr 1
  ring

/-- Compatibility of the two valuations on a uniformizer suffices for invariance of loss. -/
theorem scaledLoss_baseChange (hinj : Function.Injective (algebraMap R S))
    {π : R} (hπ : Irreducible π) {c c' : ℝ}
    (hc : ((addVal S (algebraMap R S π)).toNat : ℝ) * c' = c) (t : ℝ) :
    scaledLoss (φ.baseChange S) c' t = scaledLoss φ c t := by
  have hr := weightedRank_baseChange S φ hinj hπ 0
  rw [mul_zero, weightedRank_zero, weightedRank_zero] at hr
  unfold scaledLoss loss
  rw [hilbertPolynomial_one, hilbertPolynomial_one, hr,
    weightedRank_baseChange S φ hinj hπ, ← mul_assoc, hc]

end Ramification.DVR
