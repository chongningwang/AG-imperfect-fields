/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TwistModification
public import Ramification.ConstantNormalization

/-! # Riemann–Hurwitz on the maximal separable intermediate curve -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

omit [f.IsOver (Spec (.of k))] in
/-- For the actual separable factor of f, the numerical identity reduces to
constructing the finite modification of the Frobenius twist. -/
theorem riemannHurwitz_of_twist_map [GeometricallyIntegral (X ↘ Spec (.of k))]
    {p : ℕ} [ExpChar k p] (e : ℕ) (d : SeparableFactor k f) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let _ := Curves.ConstantExtension.integral k k X
    let _ := curve k k X
    let hq := pow_pos (expChar_pos k p) e
    ∀ (ν : d.Z ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν],
      ∃ (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e)),
        let L := factorLoss k d.h d.separable ν (p ^ e) hi hq hp
        (eulerCharBelow k X (𝟙_ X.Modules) 2 : ℝ) =
          (Field.finSepDegree Y.functionField X.functionField : ℝ) *
            eulerCharBelow k Y (𝟙_ Y.Modules) 2 - deriv L 0 ∧
          0 ≤ deriv L 0 := by
  intro _ _ _ _ _ _ _ _ _ _ hq ν _ _ _
  have H := riemannHurwitz_twist k X (p := p) e d.h d.separable ν
  let _ := d.h.functionFieldMap.hom.toAlgebra
  rw [← d.degree]
  exact H

/-- The numerical formula of Theorem A for the sum of the two intrinsic factor
losses. Both the intermediate curve and the twist map are constructed here. -/
theorem riemannHurwitz_factorLoss [GeometricallyIntegral (X ↘ Spec (.of k))]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ (d : SeparableFactor k f) (e : ℕ), Field.finInsepDegree Y.functionField X.functionField =
      p ^ e ∧
      let _ := d.overK
      let _ := d.curve
      let _ := d.regular
      let _ := d.hOver
      let _ := d.hFinite
      let _ := d.hDominant
      let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
      let _ := Curves.ConstantExtension.integral k k X
      let _ := curve k k X
      let hq := pow_pos (expChar_pos k p) e
      let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
      ∃ (ν : d.Z ⟶ base k k X) (_ : ν.IsOver (Spec (.of k))) (_ : IsFinite ν)
        (_ : IsModification ν), d.π ≫ ν ≫ projection k k X = X.iterateFrobenius p hx e ∧
        ∃ (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e)),
          let L := factorLoss k d.h d.separable ν (p ^ e) hi hq hp
          (eulerCharBelow k X (𝟙_ X.Modules) 2 : ℝ) =
            (Field.finSepDegree Y.functionField X.functionField : ℝ) *
              eulerCharBelow k Y (𝟙_ Y.Modules) 2 - deriv L 0 ∧
            0 ≤ deriv L 0 := by
  intro _
  obtain ⟨d⟩ := exists_separableFactor k f
  obtain ⟨e, hd, he⟩ := d.degree_pow p
  refine ⟨d, e, he, ?_⟩
  intro _ _ _ _ _ _ _ _ _ hq hx
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  obtain ⟨ν, hn, hf, hm, fac⟩ := twist_modification k d.π p e d.purelyInseparable hd
  exact ⟨ν, hn, hf, hm, fac, riemannHurwitz_of_twist_map k f (p := p) e d ν⟩

end Ramification.Curve
