/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TraceInverse
public import Ramification.Duality

/-! # A perfect pairing on the Dedekind image from inverse columns -/

@[expose] public section
noncomputable section

open Module Algebra Matrix
open scoped nonZeroDivisors

namespace Ramification.Dedekind

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Subalgebra R (ι → R)} (b c : Basis ι R A)

/-- The coordinate functional in position j represented in the b basis. -/
def column (j : ι) : A := ∑ r, (c r).val j • b r

def pairing : A ≃ₗ[R] Dual R A := c.equiv b.dualBasis (Equiv.refl _)

theorem pairing_column (x : A) (j : ι) :
    pairing b c x (column b c j) = x.val j := by
  change _ = A.val x j
  rw [← c.sum_repr x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pairing,
    Basis.equiv_apply, Equiv.refl_apply, column, Basis.dualBasis_apply_self, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply]
  simp [mul_comm]

variable {π : R} {m : ℕ} {u : ι → R}
  (hv : ∀ j, (column b c j).val = Pi.single j (u j))

include hv in
theorem mul_column (x : A) (j : ι) : x * column b c j = x.val j • column b c j := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_smul, hv]
  ext i
  by_cases h : i = j <;> simp [h]

variable [IsDomain R] [IsDiscreteValuationRing R] (hπ : Irreducible π)
  (hu : ∀ j, IsDiscreteValuationRing.addVal R (u j) = m)

include hv hπ hu in
theorem column_ext {φ ψ : Dual R A}
    (h : ∀ j, φ (column b c j) = ψ (column b c j)) : φ = ψ := by
  have hd (j : ι) : u j ∣ π ^ m := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hu, hπ.addVal_pow]
  choose d hd using hd
  ext x
  have he : π ^ m • x = ∑ j, (d j * x.val j) • column b c j := by
    apply Subtype.ext
    change A.val (π ^ m • x) = A.val (∑ j, (d j * x.val j) • column b c j)
    rw [map_sum]
    simp only [map_smul, Subalgebra.val_apply, hv]
    ext i
    simp [Finset.sum_apply, Pi.single_apply, hd i, mul_comm, mul_left_comm, mul_assoc]
  apply mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero)
  rw [← smul_eq_mul, ← smul_eq_mul, ← _root_.map_smul, ← _root_.map_smul, he]
  simp only [map_sum, _root_.map_smul, h]

include hv hπ hu in
theorem product_pairing (x y : A) : pairing b c x y = pairing b c 1 (x * y) := by
  have he : pairing b c x = (pairing b c 1).comp (LinearMap.mulLeft R x) := by
    apply column_ext b c hv hπ hu
    intro j
    rw [pairing_column, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_column b c hv,
      _root_.map_smul, pairing_column]
    simp
  exact LinearMap.congr_fun he y

include hv hπ hu in
theorem generator_of_columns : Nonempty (DVR.Generator A) :=
  ⟨⟨pairing b c, product_pairing b c hv hπ hu⟩⟩

section Embedding

open scoped TensorProduct

variable {O S : Type*} [CommRing O] [CommRing S] [Algebra O S] [Algebra O R]
  (σ : ι → S →ₐ[O] R) (hd : Function.Injective (embedding σ))

def imageBasis (w : Basis ι O S) : Basis ι R (embedding σ).range :=
  (w.baseChange R).map (AlgEquiv.ofInjective (embedding σ) hd).toLinearEquiv

omit [Fintype ι] [DecidableEq ι] [IsDomain R] [IsDiscreteValuationRing R] in
theorem imageBasis_apply (w : Basis ι O S) (i j : ι) :
    (imageBasis σ hd w i).val j = σ j (w i) := by
  rw [imageBasis, Basis.map_apply, Basis.baseChange_apply]
  change embedding σ (1 ⊗ₜ[O] w i) j = _
  rw [embedding_tmul, one_mul]

variable (v w : Basis ι O S)
  (h : ∀ i j, ∑ r, σ i (v r) * σ j (w r) = if i = j then u j else 0)

omit [IsDomain R] [IsDiscreteValuationRing R] in
include h in
theorem image_columns (j : ι) :
    (column (imageBasis σ hd v) (imageBasis σ hd w) j).val = Pi.single j (u j) := by
  let T := (embedding σ).range
  change T.val (∑ r, (imageBasis σ hd w r).val j • imageBasis σ hd v r) = _
  rw [map_sum]
  ext i
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Subalgebra.val_apply,
    imageBasis_apply, Pi.single_apply]
  simpa only [mul_comm] using h i j

include h hu hπ hd in
theorem image_conductor [Nonempty ι] :
    DVR.conductor (embedding σ).range = DVR.powerLattice (embedding σ).range π m := by
  have hc := embedding_conductor σ v w u h hd hπ hu
  refine le_antisymm ?_ (DVR.power_le_conductor hc)
  intro x hx
  have H (j : ι) : π ^ m ∣ x.val j := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow, ← hu j,
      IsDiscreteValuationRing.addVal_le_iff_dvd, ← single_mem_iff σ v w u h hd]
    have eq : Pi.single j (x.val j) = x.val * Pi.single j (1 : R) := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [eq]
    exact hx _
  choose y hy using H
  exact (DVR.mem_powerLattice x).mpr ⟨y, funext fun i ↦ (hy i).symm⟩

include h hu hπ hd in
theorem image_generator : Nonempty (DVR.Generator (embedding σ).range) :=
  generator_of_columns _ _ (image_columns σ hd v w h) hπ hu

end Embedding

end Ramification.Dedekind
