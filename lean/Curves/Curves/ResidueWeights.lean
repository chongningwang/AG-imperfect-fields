/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ResidueDegreePower

/-! # Residue separable degree under purely inseparable maps -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open Module

universe u

namespace Curves.HasPowers


variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [W.Over (Spec (.of k))] [V.IsCurveOver k]
  (f : V ⟶ W) [f.IsOver (Spec (.of k))] {p e : ℕ} [ExpChar k p]

theorem residue_sep_degree (x : closedPoints V) (h : HasPowers (p ^ e) (f.stalkMap x.val).hom) :
    Field.finSepDegree k (W.residueField (f x.val)) =
      Field.finSepDegree k (V.residueField x.val) := by
  let F := W.residueField (f x.val)
  let E := V.residueField x.val
  let _ := (f.residueFieldMap x.val).hom.toAlgebra
  have : IsScalarTower k F E :=
    .of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x.val c).symm
  have := finite_residueField k x
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite k _ _
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap k F).injective p
  have : IsPurelyInseparable F E := (isPurelyInseparable_iff_pow_mem F p).mpr
    fun b ↦ ⟨e, residue f x.val h b⟩
  have : FiniteDimensional k F := Module.Finite.left k F E
  have hm := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k F E
  rwa [IsPurelyInseparable.finSepDegree_eq_one F E, mul_one] at hm

theorem insep_degree_lower (E : Type u) [Field E] [Algebra k E] [FiniteDimensional k E]
    (h : ¬ Algebra.IsSeparable k E) : p ≤ Field.finInsepDegree k E := by
  obtain ⟨m, hm⟩ := finInsepDegree_eq_pow k E p
  rw [hm]
  cases m with
  | zero => exact (h ((isSeparable_iff_finInsepDegree_eq_one k E).mpr hm)).elim
  | succ m => exact Nat.le_self_pow (by omega) _

end Curves.HasPowers
