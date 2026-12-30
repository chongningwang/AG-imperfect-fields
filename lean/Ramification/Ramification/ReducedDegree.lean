/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GeneralDegree
public import Ramification.ReducedComparison
public import Curves.ReducedTwistMap

/-! # Agreement with the tensor formula for an individually reduced twist -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

variable (hs : ¬ Separable f) (d : SeparableFactor k f) (e : ℕ)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)

include hs hd

theorem reduced_loss_eq :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    ∀ [IsReduced (base k k X)] [(base k k X).IsCurveOver k]
      (μ : d.Z ⟶ base k k X) [μ.IsOver (Spec (.of k))] [IsFinite μ] [IsModification μ]
      (hi : Function.Injective μ) (hp : StalkPowers μ (p ^ e)),
      generalLoss k f p = tensorLoss k d.h d.separable μ (p ^ e) hi
        (pow_pos (expChar_pos k p) e) hp := by
  intro _ _ _ _ _ _ _ _ _ _ μ _ _ _ hi hp
  rw [generalLoss, tensorLoss_eq_factorLoss, factorLoss_eq_add, separablePart_eq k f hs d,
    inseparableLoss_eq k f p hs hd, eulerDifference, intermediateEuler_eq k f hs d,
    twistLayers_correction k X p e μ hi hp]

theorem reduced_tensor :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
    ∀ [IsReduced (base k k X)],
      let _ := curve_of_reduced k k X (frobenius_powers k p e)
      ∃ (μ : d.Z ⟶ base k k X) (_ : μ.IsOver (Spec (.of k))) (_ : IsFinite μ)
        (_ : IsModification μ), d.π ≫ μ ≫ projection k k X = X.iterateFrobenius p hx e ∧
        ∃ (hi : Function.Injective μ) (hp : StalkPowers μ (p ^ e)),
          generalLoss k f p = tensorLoss k d.h d.separable μ (p ^ e) hi
            (pow_pos (expChar_pos k p) e) hp := by
  intro _ _ _ _ _ _ _ _ hx ht _
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  obtain ⟨μ, ho, hf, hm, fac, hi, hp⟩ := reduced_twist_spec k d.π p e
    d.purelyInseparable (d.insepDegree.trans hd) ht
  exact ⟨μ, ho, hf, hm, fac, hi, fun x ↦ hp x.val,
    reduced_loss_eq k f p hs d e hd μ hi (fun x ↦ hp x.val)⟩

theorem reduced_correction :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    IsReduced (base k k X) → linearCorrection k f p = 0 := by
  intro _ ht
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k f
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := curve_of_reduced k k X (frobenius_powers k p e)
  obtain ⟨μ, ho, hf, hm, -, hi, hp⟩ := reduced_twist_spec k d.π p e
    d.purelyInseparable (d.insepDegree.trans hd) ht
  rw [linearCorrection_twist k f p hs d, insepExponent_eq k f p hd, twistCorrection]
  exact sub_eq_zero.mpr (constantLayers_colength k k X (frobenius_powers k p e)
    μ hi (fun x ↦ hp x.val)).symm

theorem reduced_inseparableLoss :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    IsReduced (base k k X) → inseparableLoss k f p = (twistLayers k X p e).loss := by
  intro _ ht
  have h := reduced_correction k f p hs e hd ht
  rw [linearCorrection, sourceTerm, ite_eq_right (insepExponent_pos k f p hs).ne',
    insepExponent_eq k f p hd] at h
  funext x
  rw [inseparableLoss_eq k f p hs hd, LayerTerm.corrected, h, Int.cast_zero, zero_mul, add_zero]

omit hd in
theorem inseparableLoss_factor_slope :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    HasDerivAt (inseparableLoss k f p)
      ((eulerCharBelow k d.Z (𝟙_ d.Z.Modules) 2 - eulerCharBelow k X (𝟙_ X.Modules) 2 : ℤ) : ℝ)
      0 := by
  intro _ _
  rw [← intermediateEuler_eq k f hs d]
  exact inseparableLoss_slope k f p

end Ramification.Curve
