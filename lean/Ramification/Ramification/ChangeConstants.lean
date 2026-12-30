/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.LineConstants
public import Curves.CoordinateMap
public import Ramification.PureLinear
public import Ramification.GeneralIndependence

/-! # Losses of the two power maps of Example 6.5 -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Ramification.Constants

open Curves.Cover Curves.ConstantExtension Ramification.Curve

attribute [local instance low] lineOver
attribute [local instance] line_curve line_regular

variable (k F : Type u) [Field k] [Field F] [Algebra k F] [FiniteDimensional k F]
  [IsPurelyInseparable k F] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Use the module structure induced by the pullback, including for endomorphisms. -/
def PureDegree {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (f : V ⟶ W) [IsDominant f] (q : ℕ) : Prop :=
  let _ := f.functionFieldMap.hom.toAlgebra
  IsPurelyInseparable W.functionField V.functionField ∧ finrank W.functionField V.functionField = q

theorem pure_degree {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (f : V ⟶ W) [IsDominant f] {q : ℕ}
    (h : let _ := f.functionFieldMap.hom.toAlgebra
         Field.finSepDegree W.functionField V.functionField = 1 ∧
         Field.finInsepDegree W.functionField V.functionField = q) :
    PureDegree f q := by
  let _ := f.functionFieldMap.hom.toAlgebra
  exact ⟨(isPurelyInseparable_iff_finSepDegree_eq_one _ _).mpr h.1, by
    rw [← Field.finSepDegree_mul_finInsepDegree, h.1, one_mul, h.2]⟩

/-- The two coordinate maps, with the degrees and losses computed over k. -/
def Pair : Prop :=
  ∃ (f : projectiveLine F ⟶ projectiveLine k)
    (g : projectiveLine F ⟶ projectiveLine F)
    (_ : IsDominant f) (_ : IsFinite f) (_ : f.IsOver (Spec (.of k)))
    (_ : IsDominant g) (_ : IsFinite g) (_ : g.IsOver (Spec (.of k))),
    let i := projectiveLine.functionFieldEquiv F
    i (f.functionFieldMap.hom ((projectiveLine.functionFieldEquiv k).symm RatFunc.X)) =
      RatFunc.X ^ p ∧
    i (g.functionFieldMap.hom (i.symm RatFunc.X)) = RatFunc.X ^ p ^ 2 ∧
    g.IsOver (Spec (.of F)) ∧ PureDegree f (p ^ 2) ∧ PureDegree g (p ^ 2) ∧
    generalLoss k f p = (fun t ↦ (1 - p : ℝ) * t) ∧ generalLoss k g p = 0 ∧
    deriv (generalLoss k f p) 0 = 1 - p ∧ deriv (generalLoss k f p) 0 < 0 ∧
    deriv (generalLoss k g p) 0 = 0 ∧ SameHigherOdd (generalLoss k f p) (generalLoss k g p)

theorem pair (hd : finrank k F = p) : Pair k F p := by
  have := line_tower k F
  let i := projectiveLine.functionFieldEquiv F
  have hp := (Fact.out : p.Prime).one_lt
  have hq : p ≤ p ^ 2 := by nlinarith
  obtain ⟨f, hf, hff, hfo, hfx, hfs, hfi⟩ := power_coordinate k (projectiveLine F) F i p 1
    (by rw [hd, pow_one])
  rw [pow_one] at hfx
  rw [hd, pow_one, ← sq] at hfi
  have := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨g, hg, hgf, hgo, hgx, hgs, hgi⟩ := power_coordinate F (projectiveLine F) F i p 2
    (by rw [finrank_self]; omega)
  rw [finrank_self, mul_one] at hgi
  have hgo' : g.IsOver (Spec (.of k)) := by
    constructor
    change g ≫ (projectiveLine F ↘ Spec (.of F)) ≫ Spec.algebraMap k F = _
    rw [← Category.assoc, comp_over g (Spec (.of F))]
    rfl
  have hr := regular_reduced_twist k F p 2 (hd.trans_le hq)
  have hL : generalLoss k f p = fun t ↦ (1 - p : ℝ) * t := by
    funext t
    rw [pure_linear k f p 2 (by decide) ⟨hfs, hfi⟩ hr, line_euler, extended_euler, hd]
    simp
  have hM : generalLoss k g p = 0 := by
    funext t
    rw [pure_linear k g p 2 (by decide) ⟨hgs, hgi⟩ hr, sub_self, zero_mul]
    rfl
  have hl : deriv (generalLoss k f p) 0 = 1 - p := by rw [hL]; simp
  exact ⟨f, g, hf, hff, hfo, hg, hgf, hgo', hfx, hgx, hgo,
    pure_degree f ⟨hfs, hfi⟩, pure_degree g ⟨hgs, hgi⟩, hL, hM, hl,
    by rw [hl]; exact sub_neg.mpr (by exact_mod_cast hp), by rw [hM]; simp,
    general_independence k f p g (hfi.trans hgi.symm)⟩

end Ramification.Constants
