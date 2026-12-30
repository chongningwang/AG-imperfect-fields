/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.IntermediateIso
public import Curves.SeparableFactor
public import Ramification.CurveTensor
public import Ramification.NormalizationIso

/-! # Comparing the losses on two models of the maximal separable subfield -/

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

/-- For two models of the same separable subfield, the normalization contributions
agree. Equality of the full tensor losses reduces to the separable contributions. -/
theorem tensorLoss_eq_iff_separable [Algebra k k] [IsIntegral (base k k X)]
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
      normalizationLoss ν q k hi hq hp = normalizationLoss ν' q k hi' hq hp' ∧
      (tensorLoss k d.h d.separable ν q hi hq hp =
          tensorLoss k d'.h d'.separable ν' q hi' hq hp' ↔
        separableLoss k d.h d.separable = separableLoss k d'.h d'.separable) := by
  intro _ d d' _ _ _ _ _ _ _ _ _ _ _ _ _ ν hn _ _ ν' hn' _ _ hi hi' hp hp' fac
  have := d.iso_over d'
  have H := normalizationLoss_iso k (d.iso d') ν ν' q hi hi' hq hp hp'
    (d.iso_twist d' ν ν' fac hn hn')
  refine ⟨H, ?_⟩
  rw [tensorLoss_eq_factorLoss, tensorLoss_eq_factorLoss, factorLoss_eq_add,
    factorLoss_eq_add, H, add_left_inj]

end Ramification.Curve
