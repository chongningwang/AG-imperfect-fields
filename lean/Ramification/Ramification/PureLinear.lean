/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.GeneralLoss
public import Ramification.LayerColength
public import Curves.DeltaIso

/-! # Pure covers with regular reduced twist -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Ramification.Curve

open MonoidalCategory AlgebraicGeometry.Scheme.Modules Curves.Modification Curves.Cover
open Curves.ConstantExtension

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

theorem degree_one (hs : Separable f)
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
          finrank Y.functionField X.functionField = 1) :
    separableLoss k f hs = 0 ∧
    eulerCharBelow k X (𝟙_ X.Modules) 2 = eulerCharBelow k Y (𝟙_ Y.Modules) 2 := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsIso f.functionFieldMap := (ConcreteCategory.isIso_iff_bijective _).mpr
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  have := modification_of_field_iso k f
  have he := (euler_eq_iff_isIso f k).mpr (IsModification.isIso_of_isFinite f)
  refine ⟨?_, he⟩
  have hr := Curves.Cover.riemannHurwitz k f hs
  let s := (differentExponent_finite_support k f hs).toFinset
  rw [hd, Int.natCast_one, one_mul, he, sub_self, mul_zero,
    finsum_eq_sum_of_support_subset _ (s := s) (by
      intro x hx
      exact (Set.Finite.mem_toFinset _).mpr (fun h ↦ hx (by simp [h]))),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at hr
  funext t
  rw [separableLoss_eq_sum]
  apply Finset.sum_eq_zero
  intro w hw
  have := Curves.finite_residueField k w
  have hn : (finrank k (X.residueField w.val) : ℤ) ≠ 0 := by
    exact_mod_cast (finrank_pos (R := k) (M := X.residueField w.val)).ne'
  have hz := (mul_eq_zero.mp (hr w hw)).resolve_left hn
  simp [(separableLocalLoss_spec k f hs w).2.mpr (by exact_mod_cast hz)]

variable (p e : ℕ) [Fact p.Prime] [CharP k p]

theorem layers_zero (hr : let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    IsRegular (base k k X).nilradical.subscheme) :
    (twistLayers k X p e).loss = 0 := by
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have hK := frobenius_powers k p e
  have := irreducible k k X hK
  have := base_noetherian k k X
  have := reduction_curve k k X hK
  let W := (base k k X).nilradical.subscheme
  let ν := (W.fromSpecStalk (genericPoint W)).fromNormalization
  have : IsRegular W := hr
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of k))
  let _ : ((W.fromSpecStalk (genericPoint W)).normalization).Over (Spec (.of k)) :=
    ⟨ν ≫ W ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Scheme.IsCurveOver.isRegular_normalization (X := W) k
  have h := reduction_powers k k X hK ν
  have hz := (completedDelta_zero_iff_isIso ν k h.1).mpr (IsModification.isIso_of_isFinite ν)
  funext t
  refine (filtrationTerm_loss k ν (p ^ e) h.1 (pow_pos (expChar_pos k p) e)
    (fun x ↦ h.2 x.val) (base k k X).nilradical.subschemeι t).trans ?_
  apply Finset.sum_eq_zero
  intro n _
  apply finsum_eq_zero_of_forall_eq_zero
  intro w
  exact congrFun (stalkLayer_zero k ν (p ^ e) h.1 (pow_pos (expChar_pos k p) e)
    (fun x ↦ h.2 x.val) (base k k X).nilradical.subschemeι w n (hz w)) t

theorem pure_linear (he : 0 < e)
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
          Field.finSepDegree Y.functionField X.functionField = 1 ∧
          Field.finInsepDegree Y.functionField X.functionField = p ^ e)
    (hr : let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
          IsRegular (base k k X).nilradical.subscheme) (t : ℝ) :
    generalLoss k f p t =
      ((eulerCharBelow k Y (𝟙_ Y.Modules) 2 : ℝ) - eulerCharBelow k X (𝟙_ X.Modules) 2) * t := by
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k f
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  have hs := inseparable_of_degree k f (Fact.out : p.Prime) he hd.2
  obtain ⟨hz, hu⟩ := degree_one k d.h d.separable (d.degree.trans hd.1)
  have hl := layers_zero k (X := X) p e hr
  rw [generalLoss, separablePart_eq k f hs d, hz, zero_add, inseparableLoss_eq k f p hs hd.2,
    eulerDifference, intermediateEuler_eq k f hs d, hu, LayerTerm.corrected,
    LayerTerm.colength_zero _ hl, hl]
  simp

end Ramification.Curve
