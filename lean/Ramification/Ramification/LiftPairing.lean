/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ParameterForm
public import Ramification.Duality

/-! # Lifting a perfect multiplication form from the special fibre -/

@[expose] public section
noncomputable section

open Module PowerSeries

namespace Ramification.Normalization

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M] [Module k⟦X⟧ M]
  [IsScalarTower k k⟦X⟧ M]

theorem scalar_form (f : Dual k M) (h : ∀ x, f ((X : k⟦X⟧) • x) = 0)
    (r : k⟦X⟧) (x : M) : f (r • x) = constantCoeff r * f x := by
  have hd : X ∣ r - C (constantCoeff r) := by simp [X_dvd_iff]
  obtain ⟨s, hs⟩ := hd
  have he := h (s • x)
  rw [← mul_smul, ← hs, sub_smul, map_sub, sub_eq_zero] at he
  exact he.trans (by rw [show C (constantCoeff r) = algebraMap k k⟦X⟧ (constantCoeff r) from rfl,
    algebraMap_smul, map_smul, smul_eq_mul])

theorem lift_form [Finite ι] (b : Basis ι k⟦X⟧ M) (f : Dual k M)
    (h : ∀ x, f ((X : k⟦X⟧) • x) = 0) :
    ∃ ρ : Dual k⟦X⟧ M, ∀ x, constantCoeff (ρ x) = f x := by
  let _ := Fintype.ofFinite ι
  refine ⟨b.constr k⟦X⟧ (fun i ↦ C (f (b i))), fun x ↦ ?_⟩
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Basis.constr_basis, smul_eq_mul, map_mul, constantCoeff_C]
  simp_rw [scalar_form f h]

omit [Module k M] [IsScalarTower k k⟦X⟧ M] in
theorem zero_of_basis [Finite ι] (b : Basis ι k⟦X⟧ M) (f : Dual k⟦X⟧ M)
    (hf : ∀ i, constantCoeff (f (b i)) = 0) (x : M) : constantCoeff (f x) = 0 := by
  let _ := Fintype.ofFinite ι
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul, map_mul, hf, mul_zero, Finset.sum_const_zero]

variable {A : Type*} [CommRing A] [Algebra k⟦X⟧ A]

def productDual (ρ : Dual k⟦X⟧ A) : A →ₗ[k⟦X⟧] Dual k⟦X⟧ A where
  toFun x := ρ.comp (LinearMap.mulLeft _ x)
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp

omit [Module k M] [IsScalarTower k k⟦X⟧ M] in
theorem repr_constant [Fintype ι] (b : Basis ι k⟦X⟧ M) (v : ι → k) (i : ι) :
    constantCoeff (b.repr (∑ j, C (v j) • b j) i) = v i := by
  classical
  simp [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem matrix_injective [Fintype ι] [DecidableEq ι] (b : Basis ι k⟦X⟧ A) (ρ : Dual k⟦X⟧ A)
    (h : ∀ x : A, (∀ y, constantCoeff (ρ (x * y)) = 0) → ∃ z, x = (X : k⟦X⟧) • z) :
    Function.Injective
      (constantCoeff.mapMatrix (LinearMap.toMatrix b b.dualBasis (productDual ρ))).mulVec := by
  let m := constantCoeff.mapMatrix (LinearMap.toMatrix b b.dualBasis (productDual ρ))
  change Function.Injective (Matrix.toLin' m)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let x := ∑ j, C (v j) • b j
  have hz (i : ι) : constantCoeff (productDual ρ x (b i)) = 0 := by
    have hi : m.mulVec v i = 0 := congrFun hv i
    simp only [m, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      LinearMap.toMatrix_apply, Basis.dualBasis_repr] at hi
    simp only [x, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_mul, constantCoeff_C]
    simpa only [mul_comm] using hi
  obtain ⟨z, he⟩ := h x (zero_of_basis b (productDual ρ x) hz)
  funext i
  have hh : constantCoeff (b.repr x i) = v i := repr_constant b v i
  rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, constantCoeff_X, zero_mul] at hh
  exact hh.symm

theorem product_bijective [Finite ι] (b : Basis ι k⟦X⟧ A) (ρ : Dual k⟦X⟧ A)
    (h : ∀ x : A, (∀ y, constantCoeff (ρ (x * y)) = 0) → ∃ z, x = (X : k⟦X⟧) • z) :
    Function.Bijective (productDual ρ) := by
  classical
  let _ := Fintype.ofFinite ι
  let m := LinearMap.toMatrix b b.dualBasis (productDual ρ)
  have hu : IsUnit m := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det,
      ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    exact matrix_injective b ρ h
  let g := Matrix.toLin b.dualBasis b (↑hu.unit⁻¹)
  have hl : g.comp (productDual ρ) = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp _ b.dualBasis, LinearMap.toMatrix_id]
    simp only [g, LinearMap.toMatrix_toLin]
    exact hu.unit.inv_val
  have hr : (productDual ρ).comp g = LinearMap.id := by
    apply (LinearMap.toMatrix b.dualBasis b.dualBasis).injective
    rw [LinearMap.toMatrix_comp _ b, LinearMap.toMatrix_id]
    simp only [g, LinearMap.toMatrix_toLin]
    exact hu.unit.val_inv
  exact Function.bijective_iff_has_inverse.mpr
    ⟨g, fun x ↦ LinearMap.congr_fun hl x, fun y ↦ LinearMap.congr_fun hr y⟩

end Ramification.Normalization
