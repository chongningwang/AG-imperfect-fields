/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FiniteQuotient
public import Ramification.GlobalPolynomial
public import Ramification.TheoremBOne
public import Ramification.CoverSymmetry

/-! # Corollary 4.3. An explicit cutoff for the genus congruence -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

section

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

include hq in
theorem conductorSum_le (hc : ∀ x : closedPoints V,
    finrank k (V.residueField x.val) * localConductor k ν hi x = 2 * completedDelta ν k x.val) :
    conductorSum k ν q hi ≤ 2 * deltaSum k ν hi := by
  rw [conductorSum, deltaSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← hc x]
  exact Nat.mul_le_mul_left _ ((ceilDiv_le_iff_le_mul hq).mpr (Nat.le_mul_of_pos_left _ hq))

theorem normalization_presents :
    PresentsOdd (normalizationLoss ν q k hi hq hp) (normalizationPolynomial k ν q hi hq hp) q
      ((q : ℝ) * conductorSum k ν q hi - 2 * deltaSum k ν hi) := by
  constructor
  · intro t
    rw [oddQuotient, atExp_reverse, shiftedSum, ← mul_neg, normalizationPolynomial_loss,
      normalizationPolynomial_loss, normalizationPolynomial_degree, deltaSum_slope k,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · intro t
    rw [atExp_reverse, ← mul_neg, normalizationPolynomial_loss]
    exact mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)

end

open Curves.Cover Curves.ConstantExtension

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
theorem cover_presents :
    ∃ P : Polynomial ℚ, ∃ r : ℝ, P.natDegree ≤ 2 * genusDrop k f d ∧
      PresentsOdd (coverLoss k f (fun _ ↦ inferInstance)) P (p ^ e : ℕ) r := by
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
  rw [coverLoss_eq_tensor k f _ hs ht, hδ]
  refine ⟨normalizationPolynomial k ν _ hi hq hw,
    ((p ^ e : ℕ) : ℝ) * conductorSum k ν (p ^ e) hi - 2 * deltaSum k ν hi, ?_, ?_⟩
  · rw [normalizationPolynomial_degree]
    exact conductorSum_le k ν _ hi hq (twist_conductor k k X ν (frobenius_powers k p e) hi hw)
  · unfold PresentsOdd
    rw [tensor_quotient]
    exact normalization_presents k ν _ hi hq hw

universe v

variable (l : Type v) [Field l] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (ψ : U ⟶ V) [IsDominant ψ] [IsFinite ψ] [ψ.IsOver (Spec (.of l))]
  [GeometricallyIntegral (U ↘ Spec (.of l))] [CharP l p]
  (d' : SeparableFactor l ψ)
  (hd' : let _ := ψ.functionFieldMap.hom.toAlgebra
         Field.finInsepDegree V.functionField U.functionField = p ^ e)
  {G : ℕ} (hu : genusDrop k f d ≤ G) (hu' : genusDrop l ψ d' ≤ G)
  (obs : ∀ i < 4 * G, oddSequence (coverLoss k f (fun _ ↦ inferInstance)) i =
    oddSequence (coverLoss l ψ (fun _ ↦ inferInstance)) i)

include he hd hd' hu hu' obs

theorem cover_finite_odd :
    SameHigherOdd (coverLoss k f (fun _ ↦ inferInstance))
      (coverLoss l ψ (fun _ ↦ inferInstance)) := by
  obtain ⟨_, _, hP, hp⟩ := cover_presents k f d he hd
  obtain ⟨_, _, hQ, hq⟩ := cover_presents l ψ d' he hd'
  exact finite_odd_recovery (coverLoss_analytic k f _) (coverLoss_analytic l ψ _) hp hq
    (by omega) (by omega) obs

theorem corollaryFourThree :
    coverResidue k f (fun _ ↦ inferInstance) = coverResidue l ψ (fun _ ↦ inferInstance) ∧
      genusDrop k f d ≡ genusDrop l ψ d' [MOD p ^ e * (p - 1) / 2] :=
  theoremB_one k f he hd d l ψ d' hd'
    (cover_finite_odd k f d he hd l ψ d' hd' hu hu' obs)

end Ramification.Curve
