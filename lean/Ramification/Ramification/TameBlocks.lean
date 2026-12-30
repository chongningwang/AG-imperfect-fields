/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TameColumns
public import Ramification.TameRecovery

/-! # Smith blocks of a tame Dedekind embedding -/

@[expose] public section
noncomputable section

open Polynomial

open Module IsLocalRing
open IsDiscreteValuationRing hiding maximalIdeal
open scoped TensorProduct

namespace Ramification.Dedekind

variable {O S R ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra O S] [IsLocalHom (algebraMap O S)] [FaithfulSMul O S]
  [Algebra O R] [IsLocalHom (algebraMap O R)] [FaithfulSMul O R]
  {r : ℕ} {z : S} {t : R}

variable [Module.Finite O S] [Module.Free O S] [Fintype ι]

theorem embedding_blocks (σ : ι → S →ₐ[O] R)
    (hc : Fintype.card ι = finrank O S) (hi : Function.Injective (embedding σ))
    (hm : 0 < (maximalIdeal S).ramificationIdx O)
    (he : (maximalIdeal R).ramificationIdx O = (maximalIdeal S).ramificationIdx O * r)
    (hl : 2 * length R ((ι → R) ⧸ LinearMap.range (embedding σ).toLinearMap) =
      ↑(finrank O S * r * ((maximalIdeal S).ramificationIdx O - 1))) :
    DVR.hilbertPolynomial (LinearMap.range (embedding σ).toLinearMap) =
      C (finrank (ResidueField O) (ResidueField S)) *
        ∑ j ∈ Finset.range ((maximalIdeal S).ramificationIdx O), X ^ (j * r) := by
  classical
  let m := (maximalIdeal S).ramificationIdx O
  let n := finrank (ResidueField O) (ResidueField S)
  have hd : m * n = finrank O S := local_degree O S
  have hc' : Fintype.card ι = Fintype.card (Fin m × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hd, hc]
  let b := (Pi.basisFun R ι).reindex (Fintype.equivOfCardEq hc')
  obtain ⟨z, hz⟩ := exists_irreducible S
  obtain ⟨t, ht⟩ := exists_irreducible R
  obtain ⟨v, d, hv⟩ := residue_basis O S hz
  rw [← DVR.sum_blocks]
  apply DVR.hilbert_of_twice_length b (fun i ↦ i.1.val * r) ht _ hi (d.baseChange R)
  · intro i
    rw [Basis.baseChange_apply, hv]
    exact column_divides σ hz ht hm he i.1.val (v i.2)
  · rw [DVR.twice_sum_blocks, hd]
    exact hl

end Ramification.Dedekind

namespace Ramification.Tame

variable {m n r : ℕ}

theorem factor_eval (m : ℕ) (t : ℝ) :
    atExp (factor m) t = (∑ j ∈ Finset.range m, Real.exp (-t) ^ j) / m := by
  rw [atExp, factor, eval₂_mul, eval₂_C, map_inv₀, map_natCast, eval₂_finsetSum,
    div_eq_inv_mul]
  simp

theorem factor_pos (hm : 0 < m) (t : ℝ) : 0 < atExp (factor m) t := by
  rw [factor_eval]
  exact div_pos (Finset.sum_pos (fun _ _ ↦ by positivity)
    ⟨0, Finset.mem_range.mpr hm⟩) (by positivity)

theorem block_eval (m n : ℕ) (hr : 0 < r) (t : ℝ) :
    (C n * ∑ j ∈ Finset.range m, X ^ (j * r) : ℕ[X]).eval₂ (Nat.castRingHom ℝ)
        (Real.exp (-((r : ℝ)⁻¹ * t))) =
      n * ∑ j ∈ Finset.range m, Real.exp (-t) ^ j := by
  rw [eval₂_mul, eval₂_C, Nat.coe_castRingHom, eval₂_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [eval₂_pow, eval₂_X, mul_comm j, pow_mul, ← Real.exp_natCast_mul, mul_neg,
    mul_inv_cancel_left₀ (by positivity : (r : ℝ) ≠ 0)]

theorem block_one (m n r : ℕ) :
    (C n * ∑ j ∈ Finset.range m, X ^ (j * r) : ℕ[X]).eval 1 = n * m := by
  simp [eval_finsetSum]

end Ramification.Tame
