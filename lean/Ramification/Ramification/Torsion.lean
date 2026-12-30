/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Definition
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Quotient.Pi

/-! # The torsion in a possibly rectangular Smith presentation (Proposition 2.3) -/

public section
noncomputable section

open Module IsLocalRing IsDiscreteValuationRing

namespace Ramification.DVR

variable {R N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup N] [Module R N] {E : Submodule R N}
  {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm E ι r)

local notation "𝔪" => maximalIdeal R

/-- The directions of the ambient basis that meet the image nontrivially. -/
private def axes : (Fin r → R) →ₗ[R] N where
  toFun c := ∑ i, c i • s.bM (s.f i)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem axes_coord (c : Fin r → R) (i : Fin r) :
    s.bM.repr (axes s c) (s.f i) = c i := by
  classical
  simp [axes, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem axes_ker :
    LinearMap.ker (E.mkQ ∘ₗ axes s) =
      Submodule.pi Set.univ (fun i ↦ 𝔪 ^ exponent s i) := by
  ext c
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_pi]
  simp only [Set.mem_univ, forall_true_left, mem_pow_iff, ← valuation_diagonal, addVal_le_iff_dvd]
  constructor
  · intro hc i
    refine ⟨s.bN.repr ⟨_, hc⟩ i, ?_⟩
    rw [← axes_coord s c i]
    exact LinearMap.congr_fun (s.coord_apply_embedding_eq_smul_coord (i := i)) ⟨_, hc⟩
  · intro hc
    choose b hb using hc
    change ∑ i, c i • s.bM (s.f i) ∈ E
    apply Submodule.sum_mem
    intro i _
    rw [hb, mul_comm, mul_smul, ← s.snf]
    exact E.smul_mem _ (s.bN i).property

private theorem axes_range :
    LinearMap.range (E.mkQ ∘ₗ axes s) = Submodule.torsion R (N ⧸ E) := by
  classical
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    change E.mkQ (∑ i, c i • s.bM (s.f i)) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    refine (Submodule.mem_torsion_iff _).mpr
      ⟨⟨s.a i, mem_nonZeroDivisors_of_ne_zero (diagonal_ne_zero s i)⟩, ?_⟩
    rw [Submonoid.smul_def, ← map_smul, ← s.snf]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (s.bN i).property
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective E x
    intro hx
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hx
    change (a : R) • E.mkQ y = 0 at ha
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
    refine ⟨fun i ↦ s.bM.repr y (s.f i), congrArg E.mkQ ?_⟩
    apply s.bM.ext_elem
    intro j
    by_cases hj : j ∈ Set.range s.f
    · obtain ⟨i, rfl⟩ := hj
      exact axes_coord s _ i
    · have he := s.repr_eq_zero_of_notMem_range ⟨_, ha⟩ hj
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at he
      rw [(mul_eq_zero.mp he).resolve_left (nonZeroDivisors.ne_zero a.property)]
      have hn (i : Fin r) : s.f i ≠ j := fun h ↦ hj ⟨i, h⟩
      simp [axes, Finsupp.finsetSum_apply, hn]

/-- Smith decomposition of the torsion submodule. No full-rank hypothesis is needed. -/
def torsionEquiv :
    Submodule.torsion R (N ⧸ E) ≃ₗ[R] ∀ i, R ⧸ 𝔪 ^ exponent s i :=
  (LinearEquiv.ofEq _ _ (axes_range s).symm).trans
    ((E.mkQ ∘ₗ axes s).quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ (axes_ker s)).trans
        (Submodule.quotientPi (fun i ↦ 𝔪 ^ exponent s i))))

theorem length_torsion :
    Module.length R (Submodule.torsion R (N ⧸ E)) = ↑(∑ i, exponent s i) := by
  rw [(torsionEquiv s).length_eq, Module.length_pi_of_fintype]
  simp [length_quotient_pow_maximalIdeal]

theorem annihilator_torsion :
    𝔪 ≤ Module.annihilator R (Submodule.torsion R (N ⧸ E)) ↔
      ∀ i, exponent s i = 0 ∨ exponent s i = 1 := by
  rw [(torsionEquiv s).annihilator_eq, Module.annihilator_pi, le_iInf_iff]
  simp only [Ideal.annihilator_quotient]
  apply forall_congr'
  intro i
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := exists_irreducible R
    have hn := mem_pow_iff.mp (h (show π ∈ 𝔪 from hπ.not_isUnit))
    rw [addVal_uniformizer hπ] at hn
    have : exponent s i ≤ 1 := by exact_mod_cast hn
    omega
  · rintro (h | h) <;> simp [h]

/-- Over a DVR, truncating a torsion quotient at level `j` truncates each
Smith exponent at `j`. -/
theorem length_truncation (h : Submodule.torsion R (N ⧸ E) = ⊤) (j : ℕ) :
    Module.length R (N ⧸ (E ⊔ 𝔪 ^ j • (⊤ : Submodule R N))) =
      ↑(∑ i, min (exponent s i) j) := by
  let U := E ⊔ 𝔪 ^ j • (⊤ : Submodule R N)
  let f := U.mkQ ∘ₗ axes s
  have hf : Function.Surjective f := by
    have hs := LinearMap.range_eq_top.mp ((axes_range s).trans h)
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U z
    obtain ⟨c, hc⟩ := hs (E.mkQ x)
    exact ⟨c, (Submodule.Quotient.eq U).mpr
      ((show E ≤ U from le_sup_left) ((Submodule.Quotient.eq E).mp hc))⟩
  have hk : LinearMap.ker f =
      Submodule.pi Set.univ (fun i ↦ 𝔪 ^ min (exponent s i) j) := by
    ext c
    rw [LinearMap.mem_ker, Submodule.mem_pi]
    change U.mkQ (axes s c) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simp only [Set.mem_univ, forall_true_left]
    constructor
    · intro hc i
      obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hc
      have hx' : s.bM.repr x (s.f i) ∈ 𝔪 ^ exponent s i := by
        rw [mem_pow_iff, ← valuation_diagonal, addVal_le_iff_dvd]
        exact ⟨s.bN.repr ⟨x, hx⟩ i,
          LinearMap.congr_fun (s.coord_apply_embedding_eq_smul_coord (i := i)) ⟨x, hx⟩⟩
      have hy' := Submodule.smul_top_le_comap_smul_top (𝔪 ^ j) (s.bM.coord (s.f i)) hy
      change s.bM.repr y (s.f i) ∈ (𝔪 ^ j) * (⊤ : Ideal R) at hy'
      rw [Ideal.mul_top] at hy'
      rw [← axes_coord s c i, ← he, map_add, Finsupp.add_apply]
      exact Submodule.add_mem _ (Ideal.pow_le_pow_right (min_le_left _ _) hx')
        (Ideal.pow_le_pow_right (min_le_right _ _) hy')
    · intro hc
      change ∑ i, c i • s.bM (s.f i) ∈ U
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      specialize hc i
      rcases le_total (exponent s i) j with hi | hi
      · rw [min_eq_left hi, mem_pow_iff, ← valuation_diagonal, addVal_le_iff_dvd] at hc
        obtain ⟨a, ha⟩ := hc
        rw [ha, mul_comm, mul_smul, ← s.snf]
        exact (show E ≤ U from le_sup_left) (E.smul_mem _ (s.bN i).property)
      · rw [min_eq_right hi] at hc
        exact (show 𝔪 ^ j • (⊤ : Submodule R N) ≤ U from le_sup_right)
          (Submodule.smul_mem_smul hc Submodule.mem_top)
  rw [← (f.quotKerEquivOfSurjective hf).length_eq, hk,
    (Submodule.quotientPi (fun i ↦ 𝔪 ^ min (exponent s i) j)).length_eq,
    Module.length_pi_of_fintype]
  simp [length_quotient_pow_maximalIdeal]

/-- The first differences of the truncated lengths count Smith orders above a threshold. -/
theorem sum_min_succ {α : Type*} [Fintype α] (a : α → ℕ) (j : ℕ) :
    ∑ i, min (a i) (j + 1) =
      (∑ i, min (a i) j) + (Finset.univ.filter fun i ↦ j < a i).card := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega

end Ramification.DVR
