/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateTensor
public import Curves.TwistParameter
public import Curves.BranchLength

/-! # Local Tate divisibility on normalized twists of regular curves -/

@[expose] public section
noncomputable section

open Module IsLocalRing CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification
open scoped TensorProduct

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))]
  {p e : ℕ} [Fact p.Prime] [CharP k p] (hK : HasPowers (p ^ e) (algebraMap k K))

include hK in
theorem stalkTensor_right (x : base k K X) (d : X.presheaf.stalk (projection k K X x)) :
    stalkTensor k K X hK x (1 ⊗ₜ[k] d) = (projection k K X).stalkMap x d := by
  let a := CommRingCat.isPushout_tensorProduct k K (X.presheaf.stalk (projection k K X x))
  let b := (stalk_pushout k K X hK x).flip
  have he := IsPushout.inr_isoIsPushout_hom _ _ a b
  exact congr($he d)

include hK in
theorem constants_pure : IsPurelyInseparable k K :=
  (isPurelyInseparable_iff_pow_mem k p).mpr fun x ↦ ⟨e, hK x⟩

variable {D A B : Type u} [CommRing D] [CommRing A] [CommRing B]
  [Algebra k D] [Algebra K A] [Algebra D A]

theorem tensor_tower (w : K ⊗[k] D ≃ₐ[K] A)
    (hw : ∀ d, w (1 ⊗ₜ[k] d) = algebraMap D A d) :
    let _ := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
    IsScalarTower k D A := by
  intro _
  apply IsScalarTower.of_algebraMap_eq
  intro x
  have h := TensorProduct.smul_tmul (R := k) x (1 : K) (1 : D)
  simp only [Algebra.smul_def, mul_one] at h
  rw [← hw, ← h]
  exact (w.commutes (algebraMap k K x)).symm

variable [X.IsCurveOver k] [IsRegular X] [(base k K X).IsCurveOver K]
  {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K] [IsRegular V]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))] [IsFinite ν] [IsModification ν]

include hK in
theorem tate_branch (hi : Function.Injective ν) (x : closedPoints V)
    (hp : HasPowers (p ^ e) (ν.stalkMap x.val).hom) :
    p - 1 ∣ 2 * (branchLength ν x.val).toNat := by
  let y := Cover.onClosed ν x
  let z : closedPoints X := ⟨_, projection_closed k K X hK y⟩
  let D := X.presheaf.stalk z.val
  let A := (base k K X).presheaf.stalk y.val
  let B := V.presheaf.stalk x.val
  have := Scheme.IsCurveOver.isNoetherian K (base k K X)
  have := closedPoint_dvr k z
  have := closedPoint_dvr K x
  have : FiniteDimensional k (ResidueField D) := finite_residueField k z
  have : FiniteDimensional K (ResidueField A) := finite_residueField K y
  let i : D →+* A := ((projection k K X).stalkMap y.val).hom
  let j : A →+* B := (ν.stalkMap x.val).hom
  let _ := i.toAlgebra
  let _ := j.toAlgebra
  let _ := (j.comp i).toAlgebra
  let _ := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  let _ := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower D A B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k K A := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k K B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K A B := stalkTower ν K x.val
  have : IsScalarTower k D A :=
    tensor_tower k K (stalkTensor k K X hK y.val) (stalkTensor_right k K X hK y.val)
  have : IsScalarTower k D B := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k K B, IsScalarTower.algebraMap_apply K A B,
      ← IsScalarTower.algebraMap_apply k K A, IsScalarTower.algebraMap_apply k D A]
    rfl
  have : Surjective (projection k K X) :=
    ⟨(HasPowers.baseChange_homeomorph _ (square k K X) hK).surjective⟩
  have hi' : Function.Injective i := (projection k K X).stalkMap_injective_of_isDominant _
  have hj : Function.Injective j := ν.stalkMap_injective_of_isDominant _
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hj
  have : FaithfulSMul D B := (faithfulSMul_iff_algebraMap_injective _ _).mpr (hj.comp hi')
  have : IsLocalHom (algebraMap D A) :=
    inferInstanceAs (IsLocalHom ((projection k K X).stalkMap y.val).hom)
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (ν.stalkMap x.val).hom)
  have : IsLocalHom (algebraMap D B) := by
    rw [IsScalarTower.algebraMap_eq D A B]
    infer_instance
  have := constants_pure k K hK
  have : FiniteDimensional K (B ⧸ (1 : Submodule A B)) :=
    finite_localQuotient ν K x.val (fun _ h ↦ hi h)
  exact TateLocal.tensor_tate (B := B) (stalkTensor k K X hK y.val)
    (stalkTensor_right k K X hK y.val) (projection_powers k K X hK y.val) hp

end Curves.ConstantExtension
