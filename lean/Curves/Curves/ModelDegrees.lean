/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Tower

/-! # Field degrees in coordinates on a finite cover -/

@[expose] public section
noncomputable section

open Module

namespace Curves.Cover

variable {K L F E : Type*} [Field K] [Field L] [Field F] [Field E]
  [Algebra K L] [Algebra F E] (i : K ≃+* F) (j : L ≃+* E)
  (h : ∀ x, j (algebraMap K L x) = algebraMap F E (i x))

def baseEquiv : letI := i.toRingHom.toAlgebra; K ≃ₐ[K] F :=
  letI := i.toRingHom.toAlgebra
  { i with commutes' := fun _ ↦ rfl }

def extensionEquiv (h : ∀ x, j (algebraMap K L x) = algebraMap F E (i x)) :
    letI := ((algebraMap F E).comp i.toRingHom).toAlgebra
    L ≃ₐ[K] E :=
  letI := ((algebraMap F E).comp i.toRingHom).toAlgebra
  { j with commutes' := h }

include h

theorem model_degree : finrank K L = finrank F E :=
  Algebra.finrank_eq_of_equiv_equiv i j (RingHom.ext fun a ↦ (h a).symm)

theorem model_sep_degree [Algebra.IsAlgebraic F E] :
    Field.finSepDegree K L = Field.finSepDegree F E := by
  let _ := i.toRingHom.toAlgebra
  let _ := ((algebraMap F E).comp i.toRingHom).toAlgebra
  have : IsScalarTower K F E := .of_algebraMap_eq fun _ ↦ rfl
  rw [Field.finSepDegree_eq_of_equiv _ _ _ (extensionEquiv i j h),
    ← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic K F E,
    ← Field.finSepDegree_eq_of_equiv _ _ _ (baseEquiv i), Field.finSepDegree_self, one_mul]

theorem model_insep_degree [Algebra.IsAlgebraic F E] :
    Field.finInsepDegree K L = Field.finInsepDegree F E := by
  let _ := i.toRingHom.toAlgebra
  let _ := ((algebraMap F E).comp i.toRingHom).toAlgebra
  have : IsScalarTower K F E := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K F := (baseEquiv i).toLinearEquiv.finiteDimensional
  rw [Field.finInsepDegree_eq_of_equiv _ _ _ (extensionEquiv i j h),
    ← Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic K F E,
    ← Field.finInsepDegree_eq_of_equiv _ _ _ (baseEquiv i),
    Algebra.IsSeparable.finInsepDegree_eq K K, one_mul]

end Curves.Cover
