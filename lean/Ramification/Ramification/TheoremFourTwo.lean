/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Bivariate
public import Ramification.CoverSymmetry
public import Ramification.CenteredPolynomial

/-! # Theorem 4.2 — symmetry of the inseparable factor -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

variable (d : SeparableFactor k f)

variable {p e : ℕ} [Fact p.Prime] [CharP k p]
  (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)

include hd he in
/-- Theorem 4.2 for any choice of the maximal separable intermediate curve.
The polynomial is computed on the normalization of the Frobenius twist. -/
theorem theoremFourTwo :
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
    let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
    let q := p ^ e
    let hq := pow_pos (expChar_pos k p) e
    let L := normalizationPart k f (fun _ ↦ inferInstance)
    let R := coverResidue k f (fun _ ↦ inferInstance)
    ∃ (ν : d.Z ⟶ base k k X) (_ : ν.IsOver (Spec (.of k))) (_ : IsFinite ν)
      (_ : IsModification ν), d.π ≫ ν ≫ projection k k X = X.iterateFrobenius p hx e ∧
      ∃ (hi : Function.Injective ν) (hw : StalkPowers ν q),
        let P := normalizationPolynomial k ν q hi hq hw
        let Ξ := centeredPolynomial P q
        (∀ t, atExp P (q * t) = Real.exp (-L t)) ∧
        2 * deriv Ξ 0 = (R : ℂ) ∧
        ((∀ z, Ξ z = Ξ (-z)) ↔ R = 0) ∧
        (R = 0 ↔ ∀ x : closedPoints d.Z, q ∣ localConductor k ν hi x) ∧
        (R = 0 ↔ ∀ t, L t - L (-t) = 2 * genusDrop k f d * t) ∧
        (R = 0 ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance))) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  obtain ⟨ν, hn, hf, hm, fac⟩ := twist_modification k d.π p e d.purelyInseparable
    (d.insepDegree.trans hd)
  obtain ⟨hi, hw, _⟩ := riemannHurwitz_of_twist_map k f (p := p) e d ν
  let hq := pow_pos (expChar_pos k p) e
  have ht : IsTensorLoss k f p (tensorLoss k d.h d.separable ν (p ^ e) hi hq hw) :=
    ⟨d, e, hd, ν, hn, hf, hm, fac, hi, hw, rfl⟩
  have hs := inseparable_of_degree k f (Fact.out : p.Prime) he hd
  have hδ : genusDrop k f d = deltaSum k ν hi := by
    unfold genusDrop
    rw [deltaSum_genus k d.π ν hi, Nat.add_sub_cancel_left]
  refine ⟨ν, hn, hf, hm, fac, hi, hw, ?_⟩
  have hL : normalizationPart k f (fun _ ↦ inferInstance) =
      normalizationLoss ν (p ^ e) k hi hq hw := by
    rw [normalizationPart, separablePart_eq k f hs d, coverLoss_eq_tensor k f _ hs ht,
      tensorLoss_eq_factorLoss, factorLoss_eq_add, add_sub_cancel_left]
  have hK := frobenius_powers k p e
  have hc := twist_conductor k k X ν hK hi hw
  have hr := coverResidue_spec k f (fun _ ↦ inferInstance)
  rw [coverLoss_eq_tensor k f _ hs ht] at hr
  have hR := tendsto_nhds_unique hr (twist_tensor_residue k k X ν hK hi hw d.h d.separable)
  have hdiv : coverResidue k f (fun _ ↦ inferInstance) = 0 ↔
      ∀ x : closedPoints d.Z, p ^ e ∣ localConductor k ν hi x := by
    rw [hR, Nat.cast_eq_zero, conductorResidue_zero_iff k ν _ hi hq hc]
  have hfun := hdiv.trans (normalization_functional_iff k ν _ hi hq hw hc).symm
  have hP := normalizationPolynomial_loss k ν _ hi hq hw
  have hcalc := centeredPolynomial_symmetry hP (normalizationPolynomial_one k ν _ hi hq hw)
    (normalizationLoss_analytic k ν _ hi hq hw 0).differentiableAt
    (R := coverResidue k f (fun _ ↦ inferInstance)) (by
      rw [hR, conductorResidue_eq k ν _ hi hq hc, normalizationPolynomial_degree, deltaSum_slope k])
    (by rw [deltaSum_slope k]; exact hfun.mp)
  dsimp only
  rw [hL, hδ]
  exact ⟨hP, hcalc.1, hcalc.2, hdiv, hfun, (cover_odd_iff k f _).symm⟩

end Ramification.Curve
