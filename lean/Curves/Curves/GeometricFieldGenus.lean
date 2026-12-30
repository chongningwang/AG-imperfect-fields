/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.NormalizationFieldGenus
public import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField

/-! # The geometric genus as the genus of a constant compositum -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves

open scoped TensorProduct
open ConstantExtension
attribute [local instance] ConstantExtension.over

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_compositum (K : Type u) [Field K] [Algebra k K] [IsDomain (E ⊗[k] K)] :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : Algebra K F) (_ : Algebra E F)
      (_ : IsScalarTower k K F) (_ : IsScalarTower k E F), constantCompositum E K F = ⊤ := by
  let R := E ⊗[k] K
  let _ : Algebra K R := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower k K R := Algebra.TensorProduct.right_isScalarTower
  let F := FractionRing R
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k)⟩

variable (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [GeometricallyIntegral (X ↘ Spec (.of k))]

theorem geometric_field_genus {F : Type u} [Field F] [Algebra k F]
    [Algebra (AlgebraicClosure k) F] [Algebra X.functionField F]
    [IsScalarTower k (AlgebraicClosure k) F] [IsScalarTower k X.functionField F]
    (hc : constantCompositum X.functionField (AlgebraicClosure k) F = ⊤) :
    geometricGenus k X = genus (AlgebraicClosure k) F := by
  let K := AlgebraicClosure k
  have := ConstantExtension.integral k K X
  have := curve k K X
  obtain ⟨i⟩ := nonempty_functionField_algEquiv_of_isPullback (square k K X) hc
  exact (normalization_field_genus K (base k K X)).trans
    (genus_eq_of_ringEquiv (RingEquiv.refl K) i.toRingEquiv i.commutes).symm

theorem geometric_genus_model (i : X.functionField ≃ₐ[k] E) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : Algebra (AlgebraicClosure k) F)
      (_ : Algebra E F) (_ : IsScalarTower k (AlgebraicClosure k) F) (_ : IsScalarTower k E F),
      constantCompositum E (AlgebraicClosure k) F = ⊤ ∧
        geometricGenus k X = genus (AlgebraicClosure k) F := by
  let j := Algebra.TensorProduct.congr i.symm
    (AlgEquiv.refl : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
  have := Function.Injective.isDomain j j.injective
  obtain ⟨F, _, _, _, _, _, _, hc⟩ := exists_compositum (k := k) (E := E) (AlgebraicClosure k)
  let _ : Algebra X.functionField F :=
    ((algebraMap E F).comp (i : X.functionField →+* E)).toAlgebra
  have : IsScalarTower k X.functionField F := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply k E F]
  have hr : (algebraMap X.functionField F).range = (algebraMap E F).range := by
    ext z
    simp [RingHom.algebraMap_toAlgebra, i.surjective.exists]
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hc, geometric_field_genus X
      ((constantCompositum_eq_top_iff_of_range_eq E (AlgebraicClosure k) F hr).mpr hc)⟩

theorem smooth_iff_geometric_genus :
    Smooth (X ↘ Spec (.of k)) ↔ geometricGenus k X = X.genus k := by
  rw [← geometricDeltas_zero]
  have hs := geometricDeltas_genus k X
  constructor
  · intro h
    simpa [h] using hs
  · intro h
    by_contra hn
    obtain ⟨n, hm⟩ := Multiset.exists_mem_of_ne_zero hn
    have := geometricDeltas_pos k X n hm
    have := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) n hm
    omega

end Curves
