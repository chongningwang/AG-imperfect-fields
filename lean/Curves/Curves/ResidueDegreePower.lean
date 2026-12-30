/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.RadicialStage
public import Curves.BranchLength

/-! # Residue degree ratios for maps containing Frobenius powers -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.HasPowers

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [W.Over (Spec (.of k))] [V.IsCurveOver k]
  (f : V ⟶ W) [f.IsOver (Spec (.of k))] {p e : ℕ} [ExpChar k p]

theorem residue_degree (x : closedPoints V) (h : HasPowers (p ^ e) (f.stalkMap x.val).hom) :
    ∃ m : ℕ, finrank k (V.residueField x.val) =
      finrank k (W.residueField (f x.val)) * p ^ m := by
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
  obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow F E p
  exact ⟨m, by rw [← hm]; exact (finrank_mul_finrank k F E).symm⟩

end Curves.HasPowers
