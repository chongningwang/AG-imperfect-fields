/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.StalkLayer

/-! # Colengths of the filtration terms -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification

theorem LayerTerm.colength_zero {q : ℕ} (a : LayerTerm q) (h : a.loss = 0) :
    a.colength = 0 := by
  have hs := a.slope
  rw [h] at hs
  exact_mod_cast hs.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

namespace Normalization

open Curves.NormalizedModule

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] {A : Subalgebra k B} {q : ℕ}
  (R M : Type*) [CommRing R] [Algebra R B] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] (p : Parameter A q)

theorem moduleTerm_colength :
    (moduleTerm R M p).colength = finrank k (Hull R B M ⧸ sourceSpan A) := by
  have := finite R B M
  have := free R B M
  unfold moduleTerm
  split
  · rfl
  · rename_i h
    have := not_nontrivial_iff_subsingleton.mp h
    exact finrank_zero_of_subsingleton.symm

end Normalization

end Ramification

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Curves.GenericFiltration

variable {T : Scheme.{u}} [IrreducibleSpace T] [IsLocallyNoetherian T]
  (i : W ⟶ T) (x : closedPoints V) (j : ℕ)

open Curves.NormalizedModule

abbrev pieceDefect :=
  letI := layerAction ν i x
  let y := i (ν x.val)
  Hull (T.presheaf.stalk y) (completedStalk x.val) (Piece T y j) ⧸
    sourceSpan (completedBase ν k x.val)

theorem stalkLayer_colength :
    (stalkLayer k ν q hi hq hp i x j).colength = finrank k (pieceDefect k ν i x j) := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  let _ := layerAction ν i x
  have := finite_piece T (i (ν x.val)) j
  unfold stalkLayer
  exact Normalization.moduleTerm_colength _ _ _

theorem stalkLayer_colength_zero (h : completedDelta ν k x.val = 0) :
    (stalkLayer k ν q hi hq hp i x j).colength = 0 :=
  LayerTerm.colength_zero _ (stalkLayer_zero k ν q hi hq hp i x j h)

theorem globalLayer_colength : ((globalLayer k ν q hi hq hp i j).colength : ℤ) =
    ∑ᶠ y : closedPoints V, ((stalkLayer k ν q hi hq hp i y j).colength : ℤ) := by
  symm
  rw [finsum_eq_sum_of_support_subset _ (s := (completedDelta_finite_support ν k hi).toFinset)]
  · simp [globalLayer, LayerTerm.sum]
  · intro y hy
    rw [Set.Finite.coe_toFinset]
    intro hz
    exact hy (by simp [stalkLayer_colength_zero k ν q hi hq hp i y j hz])

end Ramification.Curve
