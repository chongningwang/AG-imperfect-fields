/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ModuleLayer
public import Curves.GenericInjection

/-! # The generic filtration on completed branches -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Curves.GenericFiltration

variable {T : Scheme.{u}} [IrreducibleSpace T] [IsLocallyNoetherian T]
  (i : W ⟶ T) (x : closedPoints V) (j : ℕ)

abbrev layerAction :
    Algebra (T.presheaf.stalk (i (ν x.val))) (completedStalk x.val) :=
  ((algebraMap (V.presheaf.stalk x.val) (completedStalk x.val)).comp
    ((ν.stalkMap x.val).hom.comp (i.stalkMap (ν x.val)).hom)).toAlgebra

def stalkLayer : LayerTerm q := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  let z := IsDiscreteValuationRing.exists_irreducible (completedStalk x.val)
  let r := Normalization.Parameter.ofUniformizer hq (completed_powers ν q k hi hp x)
    z.choose z.choose_spec
  let _ := layerAction ν i x
  let y := i (ν x.val)
  have := finite_piece T y j
  exact Normalization.moduleTerm (T.presheaf.stalk y) (Piece T y j) r

omit [IsRegular V] in
theorem completedBase_full (h : completedDelta ν k x.val = 0) (hi : Function.Injective ν) :
    completedBase ν k x.val = ⊤ := by
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have hs := (finrank_zero_iff (R := k)
    (M := completedStalk x.val ⧸ (completedBase ν k x.val).toSubmodule)).mp h
  exact top_unique fun b _ ↦
    (Submodule.Quotient.mk_eq_zero (completedBase ν k x.val).toSubmodule).mp
      (Subsingleton.elim _ _)

theorem stalkLayer_zero (h : completedDelta ν k x.val = 0) :
    (stalkLayer k ν q hi hq hp i x j).loss = 0 := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  let _ := layerAction ν i x
  have := finite_piece T (i (ν x.val)) j
  unfold stalkLayer
  exact Normalization.moduleTerm_of_full _ _ _ (completedBase_full k ν x h hi)

def globalLayer : LayerTerm q :=
  LayerTerm.sum (completedDelta_finite_support ν k hi).toFinset
    (fun y ↦ stalkLayer k ν q hi hq hp i y j)

theorem globalLayer_loss (t : ℝ) : (globalLayer k ν q hi hq hp i j).loss t =
    ∑ᶠ y : closedPoints V, (stalkLayer k ν q hi hq hp i y j).loss t := by
  symm
  apply finsum_eq_sum_of_support_subset _ (s := (completedDelta_finite_support ν k hi).toFinset)
  intro y hy
  rw [Set.Finite.coe_toFinset]
  intro hz
  exact hy (congrFun (stalkLayer_zero k ν q hi hq hp i y j hz) t)

def filtrationTerm : LayerTerm q :=
  LayerTerm.sum (Finset.range (depth T)) (globalLayer k ν q hi hq hp i)

theorem filtrationTerm_slope :
    HasDerivAt (filtrationTerm k ν q hi hq hp i).loss
      (↑(∑ n ∈ Finset.range (depth T), (globalLayer k ν q hi hq hp i n).colength) : ℝ) 0 :=
  (filtrationTerm k ν q hi hq hp i).slope

theorem filtrationTerm_loss (t : ℝ) :
    (filtrationTerm k ν q hi hq hp i).loss t =
      ∑ n ∈ Finset.range (depth T), ∑ᶠ y : closedPoints V,
        (stalkLayer k ν q hi hq hp i y n).loss t :=
  Finset.sum_congr (rfl : Finset.range (depth T) = _) fun n _ ↦
    globalLayer_loss k ν q hi hq hp i n t

end Ramification.Curve
