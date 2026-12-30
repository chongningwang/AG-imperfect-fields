/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ModelComparison
public import Ramification.SeparableIso

/-! # Independence of the global tensor loss from the intermediate model -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f]

/-- The separable contribution is intrinsic to the specified subfield. -/
theorem separableLoss_model :
    let _ := f.functionFieldMap.hom.toAlgebra
    ∀ (d d' : SeparableFactor k f),
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    let _ := d'.overK
    let _ := d'.curve
    let _ := d'.regular
    let _ := d'.hOver
    let _ := d'.hFinite
    let _ := d'.hDominant
    separableLoss k d.h d.separable = separableLoss k d'.h d'.separable := by
  intro _ d d' _ _ _ _ _ _ _ _ _ _ _ _
  have := d.iso_over d'
  exact separableLoss_iso k (d.iso d') d.h d.separable d'.h d'.separable (d.iso_h d')

/-- The tensor losses agree whenever both models factor the same map to the twist. -/
theorem tensorLoss_model [Algebra k k] [IsIntegral (base k k X)]
    (q : ℕ) (hq : 0 < q) :
    let _ := f.functionFieldMap.hom.toAlgebra
    ∀ (d d' : SeparableFactor k f),
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    let _ := d'.overK
    let _ := d'.curve
    let _ := d'.regular
    let _ := d'.hOver
    let _ := d'.hFinite
    let _ := d'.hDominant
    let _ := curve k k X
    ∀ (ν : d.Z ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν]
      (ν' : d'.Z ⟶ base k k X) [ν'.IsOver (Spec (.of k))] [IsFinite ν'] [IsModification ν']
      (hi : Function.Injective ν) (hi' : Function.Injective ν')
      (hp : StalkPowers ν q) (hp' : StalkPowers ν' q),
      d.π ≫ ν ≫ projection k k X = d'.π ≫ ν' ≫ projection k k X →
      tensorLoss k d.h d.separable ν q hi hq hp =
        tensorLoss k d'.h d'.separable ν' q hi' hq hp' := by
  intro _ d d' _ _ _ _ _ _ _ _ _ _ _ _ _ ν hn _ _ ν' hn' _ _ hi hi' hp hp' fac
  exact (tensorLoss_eq_iff_separable k f q hq d d' ν ν' hi hi' hp hp' fac).2.mpr
    (separableLoss_model k f d d')

end Ramification.Curve
