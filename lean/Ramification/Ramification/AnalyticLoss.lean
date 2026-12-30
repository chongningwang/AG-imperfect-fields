/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GlobalLoss
public import Ramification.Odd

/-! # Real analyticity of the global loss -/

@[expose] public section
noncomputable section

open Module IsLocalRing IsDedekindDomain
open scoped AdicCompletionExtension

namespace Ramification.DVR

theorem scaledLoss_analytic {R M N : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Free R N] [Module.Finite R N] (φ : M →ₗ[R] N) (c t : ℝ) :
    AnalyticAt ℝ (scaledLoss φ c) t := by
  by_cases h : 0 < finrank R (LinearMap.range φ)
  · exact (loss_analytic φ h _).fun_comp (f := fun x ↦ c * x) (by fun_prop)
  · have he : scaledLoss φ c = fun _ ↦ 0 := by
      funext x
      simp [scaledLoss, loss, hilbertPolynomial_one, Nat.eq_zero_of_not_pos h]
    rw [he]
    exact analyticAt_const

end Ramification.DVR

universe u

namespace Ramification.Dedekind

section Complete

variable (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [Algebra O F] [IsFractionRing O F]
  [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E]

theorem separableLoss_analytic (t : ℝ) : AnalyticAt ℝ (separableLoss O F E) t := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have := integralClosure_dvr O F L
  exact DVR.scaledLoss_analytic (embedding (integralEmbeddings O F E L)).toLinearMap
    (relativeIndex O F E L : ℝ)⁻¹ t

end Complete

variable (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

theorem branchLoss_analytic (t : ℝ) : AnalyticAt ℝ (branchLoss A K L q) t := by
  unfold branchLoss
  extract_lets
  apply separableLoss_analytic

end Ramification.Dedekind

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)

theorem separableLocalLoss_analytic (x : closedPoints X) (t : ℝ) :
    AnalyticAt ℝ (separableLocalLoss k f hs x) t := by
  unfold separableLocalLoss
  extract_lets
  apply Dedekind.branchLoss_analytic

theorem separableLoss_analytic (t : ℝ) : AnalyticAt ℝ (separableLoss k f hs) t := by
  rw [funext (separableLoss_eq_sum k f hs)]
  exact Finset.analyticAt_fun_sum _ fun x _ ↦
    analyticAt_const.mul (separableLocalLoss_analytic k f hs x t)

end Ramification.Curve

namespace Ramification.Normalization

theorem loss_analytic {k B : Type*} [Field k] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra k B] {A : Subalgebra k B} {q : ℕ}
    [FiniteDimensional k (B ⧸ A.toSubmodule)] [FiniteDimensional k (ResidueField B)]
    [IsAdicComplete (maximalIdeal B) B] (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A) (t : ℝ) :
    AnalyticAt ℝ (loss hq ha) t := by
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible B
  let p := Parameter.ofUniformizer hq ha s hs
  let _ := p.algebra
  have := p.finite
  have := p.free_rank.1
  rw [loss_eq hq ha p]
  exact DVR.scaledLoss_analytic p.lattice.toSubmodule.subtype q t

end Ramification.Normalization

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y W : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]
  (ν : X ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

theorem normalizationLocalLoss_analytic (x : closedPoints X) (t : ℝ) :
    AnalyticAt ℝ (normalizationLocalLoss ν q k hi hq hp x) t := by
  unfold normalizationLocalLoss
  extract_lets
  apply Normalization.loss_analytic

theorem normalizationLoss_analytic (t : ℝ) :
    AnalyticAt ℝ (normalizationLoss ν q k hi hq hp) t := by
  rw [funext (normalizationLoss_eq_sum ν q k hi hq hp)]
  exact Finset.analyticAt_fun_sum _ fun x _ ↦
    analyticAt_const.mul (normalizationLocalLoss_analytic k ν q hi hq hp x t)

theorem tensorLoss_analytic (hs : Separable f) (t : ℝ) :
    AnalyticAt ℝ (tensorLoss k f hs ν q hi hq hp) t := by
  rw [tensorLoss_eq_factorLoss, factorLoss_eq_add]
  exact (separableLoss_analytic k f hs t).add (normalizationLoss_analytic k ν q hi hq hp t)

attribute [local instance] Curves.ConstantExtension.over

theorem coverLoss_analytic (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))
    (t : ℝ) : AnalyticAt ℝ (coverLoss k f hgeo) t := by
  by_cases hs : Separable f
  · rw [coverLoss_eq_separable k f hgeo hs]
    exact separableLoss_analytic k f hs t
  · have := hgeo hs
    obtain ⟨p, hp, hc⟩ := positive_of_inseparable k f hs
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨d, e, he, ν, hn, hf, hm, fac, hi, hw, H⟩ := riemannHurwitz_tensorLoss k f p
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    have := d.curve
    have := d.regular
    have := d.hOver
    have := d.hFinite
    have := d.hDominant
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    have := Curves.ConstantExtension.integral k k X
    have := Curves.ConstantExtension.curve k k X
    let hq := pow_pos (expChar_pos k p) e
    have ht : IsTensorLoss k f p (tensorLoss k d.h d.separable ν (p ^ e) hi hq hw) :=
      ⟨d, e, he, ν, hn, hf, hm, fac, hi, hw, rfl⟩
    rw [coverLoss_eq_tensor k f hgeo hs ht]
    exact tensorLoss_analytic k d.h ν _ hi hq hw d.separable t

end Ramification.Curve
