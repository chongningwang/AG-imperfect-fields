/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Definition

/-! # Weighted rank under composition (Remark 2.2)

Count the orders below each cutoff by taking a quotient of the special fibre. A map
whose kernel vanishes modulo the cutoff under the composite bounds this count.
-/

@[expose] public section
noncomputable section

open Module TensorProduct IsLocalRing IsDiscreteValuationRing

namespace Ramification.DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {M N P Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

local notation "𝕜" => ResidueField R
local notation "𝔪" => maximalIdeal R

/-- The number of nonzero Smith entries of order strictly below `n`. -/
def below (φ : M →ₗ[R] N) (n : ℕ) : ℕ :=
  finrank 𝕜 ((𝕜 ⊗[R] LinearMap.range φ) ⧸ filtration (LinearMap.range φ) n)

theorem below_eq_count [Module.Finite R N] (φ : M →ₗ[R] N)
    {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm (LinearMap.range φ) ι r) (n : ℕ) :
    below φ n = (Finset.univ.filter fun i ↦ exponent s i < n).card := by
  have : Free R (LinearMap.range φ) := Free.of_basis s.bN
  have h := (filtration (LinearMap.range φ) n).finrank_quotient_add_finrank
  rw [finrank_filtration s, finrank_baseChange, finrank_eq_card_basis s.bN] at h
  unfold below
  apply Nat.add_right_cancel (m := (Finset.univ.filter fun i ↦ n ≤ exponent s i).card)
  rw [h]
  simpa only [not_lt, Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ exponent s i < n)).symm

theorem below_le [Free R P] [Module.Finite R P] (φ : M →ₗ[R] N) (p : M →ₗ[R] P) (n : ℕ)
    (h : ∀ x, p x = 0 → φ x ∈ 𝔪 ^ n • (⊤ : Submodule R N)) :
    below φ n ≤ finrank R P := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property p.rangeRestrict LinearMap.id
    p.surjective_rangeRestrict
  let q := (filtration (LinearMap.range φ) n).mkQ
  let g := q ∘ₗ (φ.rangeRestrict ∘ₗ l).baseChange 𝕜
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨w, rfl⟩ := (filtration (LinearMap.range φ) n).mkQ_surjective z
    obtain ⟨y, rfl⟩ := TensorProduct.mk_surjective R _ 𝕜 residue_surjective w
    obtain ⟨x, rfl⟩ := φ.surjective_rangeRestrict y
    refine ⟨(1 : 𝕜) ⊗ₜ[R] p.rangeRestrict x, ?_⟩
    change q ((1 : 𝕜) ⊗ₜ[R] φ.rangeRestrict (l (p.rangeRestrict x))) =
      q ((1 : 𝕜) ⊗ₜ[R] φ.rangeRestrict x)
    rw [← sub_eq_zero, ← map_sub, ← tmul_sub, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_filtration_iff]
    refine ⟨_, h _ ?_, rfl⟩
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hl (p.rangeRestrict x))
  have hle := LinearMap.finrank_le_finrank_of_surjective hg
  rw [finrank_baseChange] at hle
  exact hle.trans (LinearMap.range p).finrank_le

theorem below_comp [Module.Finite R N] [Free R N] (φ : M →ₗ[R] N)
    (A : N →ₗ[R] Q) (B : P →ₗ[R] M) (n : ℕ) :
    below (A ∘ₗ φ ∘ₗ B) n ≤ below φ n := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  let I := {i // exponent s i < n}
  let p : P →ₗ[R] (I → R) := LinearMap.pi fun i ↦
    s.bN.coord i.val ∘ₗ φ.rangeRestrict ∘ₗ B
  rw [below_eq_count φ s, ← Fintype.card_subtype, ← Module.finrank_pi R]
  apply below_le _ p
  intro x hx
  apply Submodule.smul_top_le_comap_smul_top (𝔪 ^ n) A
  let y := φ.rangeRestrict (B x)
  change (y : N) ∈ 𝔪 ^ n • (⊤ : Submodule R N)
  rw [← s.bN.sum_repr y, Submodule.coe_sum]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : exponent s i < n
  · have hz : s.bN.repr y i = 0 := congrFun hx ⟨i, hi⟩
    rw [hz, zero_smul, Submodule.coe_zero]
    exact Submodule.zero_mem _
  · rw [Submodule.coe_smul_of_tower, s.snf]
    apply Submodule.smul_mem
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    rw [mem_pow_iff, valuation_diagonal]
    exact_mod_cast le_of_not_gt hi

private theorem weight_sum (w : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    w a = (∑ k ∈ Finset.range b, if a ≤ k then w k - w (k + 1) else 0) + w b := by
  let v (k : ℕ) := w (max a k)
  have H (k : ℕ) : (if a ≤ k then w k - w (k + 1) else 0) = v k - v (k + 1) := by
    by_cases hk : a ≤ k
    · simp [hk, v, max_eq_right (Nat.le_succ_of_le hk)]
    · have hka : k + 1 ≤ a := Nat.lt_of_not_ge hk
      simp [hk, v, max_eq_left (le_of_not_ge hk), max_eq_left hka]
  simp_rw [H]
  rw [Finset.sum_range_sub']
  simp [v, max_eq_right h]

private theorem weightedRank_sum [Free R N] [Module.Finite R N] (φ : M →ₗ[R] N)
    {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm (LinearMap.range φ) ι r)
    (b : ℕ) (hb : ∀ i, exponent s i ≤ b) (t : ℝ) :
    let w (n : ℕ) := Real.exp (-t * (n : ℝ))
    weightedRank φ t =
      (∑ k ∈ Finset.range b, (below φ (k + 1) : ℝ) * (w k - w (k + 1))) +
        (below φ (b + 1) : ℝ) * w b := by
  intro w
  rw [weightedRank_smith φ s]
  change (∑ i, w (exponent s i)) = _
  rw [Finset.sum_congr rfl (fun i _ ↦ weight_sum w (hb i)), Finset.sum_add_distrib,
    Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [below_eq_count φ s]
    simp only [Nat.lt_succ_iff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · rw [below_eq_count φ s, Finset.filter_true_of_mem (fun i _ ↦ Nat.lt_succ_of_le (hb i)),
      Finset.sum_const, nsmul_eq_mul]

/-- Pre- and postcomposition can only decrease the weighted rank at nonnegative parameters. -/
theorem weightedRank_comp [Module.Finite R N] [Free R N] [Module.Finite R Q] [Free R Q]
    (φ : M →ₗ[R] N) (A : N →ₗ[R] Q) (B : P →ₗ[R] M) {t : ℝ} (ht : 0 ≤ t) :
    weightedRank (A ∘ₗ φ ∘ₗ B) t ≤ weightedRank φ t := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  obtain ⟨r', s'⟩ := (LinearMap.range (A ∘ₗ φ ∘ₗ B)).smithNormalForm (Module.finBasis R Q)
  let b := max (Finset.univ.sup (exponent s)) (Finset.univ.sup (exponent s'))
  rw [weightedRank_sum φ s b (fun i ↦ le_max_of_le_left (Finset.le_sup (Finset.mem_univ i))),
    weightedRank_sum _ s' b (fun i ↦ le_max_of_le_right (Finset.le_sup (Finset.mem_univ i)))]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
  · refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (below_comp φ A B _)) (sub_nonneg.mpr ?_)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by norm_cast; omega) (neg_nonpos.mpr ht))
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (below_comp φ A B _)) (Real.exp_pos _).le

end Ramification.DVR
