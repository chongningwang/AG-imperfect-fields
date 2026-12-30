/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ResidueRules

/-! # Existence of the limiting residue of a cover -/

@[expose] public section
noncomputable section

open Module IsLocalRing IsDedekindDomain
open scoped AdicCompletionExtension

universe u

namespace Ramification.Dedekind

section Complete

variable (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [Algebra O F] [IsFractionRing O F]
  [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E]

theorem separableLoss_residue : ∃ r, HasResidue (separableLoss O F E) r := by
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ := j.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  let L := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let _ := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F L := .of_algebraMap_eq fun _ ↦ rfl
  have := integralClosure_dvr O F L
  exact DVR.exists_residue_scaledLoss (embedding (integralEmbeddings O F E L)).toLinearMap
    (inv_pos.mpr (by exact_mod_cast relativeIndex_pos O F E L : (0 : ℝ) < relativeIndex O F E L))

end Complete

variable (A K L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  (q : (maximalIdeal A).primesOver (integralClosure A L))

theorem branchLoss_residue : ∃ r, HasResidue (branchLoss A K L q) r := by
  unfold branchLoss
  extract_lets
  apply separableLoss_residue

end Ramification.Dedekind

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)

theorem separableLocalLoss_residue (x : closedPoints X) :
    ∃ r, HasResidue (separableLocalLoss k f hs x) r := by
  unfold separableLocalLoss
  extract_lets
  apply Dedekind.branchLoss_residue

theorem separableLoss_residue : ∃ r, HasResidue (separableLoss k f hs) r := by
  rw [funext (separableLoss_eq_sum k f hs)]
  exact exists_residue_sum _ (separableLocalLoss k f hs)
    (fun x ↦ finrank k (X.residueField x.val)) (separableLocalLoss_residue k f hs)
    (separableLocalLoss_analytic k f hs)

end Ramification.Curve

namespace Ramification.Normalization

theorem loss_residue {k B : Type*} [Field k] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra k B] {A : Subalgebra k B} {q : ℕ}
    [FiniteDimensional k (B ⧸ A.toSubmodule)] [FiniteDimensional k (ResidueField B)]
    [IsAdicComplete (maximalIdeal B) B] (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A) :
    ∃ r, HasResidue (loss hq ha) r := by
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible B
  let p := Parameter.ofUniformizer hq ha s hs
  let _ := p.algebra
  have := p.finite
  have := p.free_rank.1
  rw [loss_eq hq ha p]
  exact DVR.exists_residue_scaledLoss p.lattice.toSubmodule.subtype
    (by exact_mod_cast hq : (0 : ℝ) < q)

end Ramification.Normalization

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y W : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]
  (ν : X ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

theorem normalizationLocalLoss_residue (x : closedPoints X) :
    ∃ r, HasResidue (normalizationLocalLoss ν q k hi hq hp x) r := by
  unfold normalizationLocalLoss
  extract_lets
  apply Normalization.loss_residue

theorem normalizationLoss_residue :
    ∃ r, HasResidue (normalizationLoss ν q k hi hq hp) r := by
  rw [funext (normalizationLoss_eq_sum ν q k hi hq hp)]
  exact exists_residue_sum _ (normalizationLocalLoss ν q k hi hq hp)
    (fun x ↦ finrank k (X.residueField x.val)) (normalizationLocalLoss_residue k ν q hi hq hp)
    (normalizationLocalLoss_analytic k ν q hi hq hp)

theorem tensorLoss_residue (hs : Separable f) :
    ∃ r, HasResidue (tensorLoss k f hs ν q hi hq hp) r := by
  rw [tensorLoss_eq_factorLoss, factorLoss_eq_add]
  obtain ⟨r, hr⟩ := separableLoss_residue k f hs
  obtain ⟨s, hs'⟩ := normalizationLoss_residue k ν q hi hq hp
  exact ⟨_, hr.add hs' (fun t ↦ (separableLoss_analytic k f hs t).differentiableAt)
    (fun t ↦ (normalizationLoss_analytic k ν q hi hq hp t).differentiableAt)⟩

attribute [local instance] Curves.ConstantExtension.over

theorem coverLoss_residue (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))
    : ∃ r, HasResidue (coverLoss k f hgeo) r := by
  by_cases hs : Separable f
  · rw [coverLoss_eq_separable k f hgeo hs]
    exact separableLoss_residue k f hs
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
    exact tensorLoss_residue k d.h ν _ hi hq hw d.separable

variable (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))

/-- The limiting residue R of the cover in Section 4. -/
def coverResidue : ℝ := (coverLoss_residue k f hgeo).choose

theorem coverResidue_spec : HasResidue (coverLoss k f hgeo) (coverResidue k f hgeo) :=
  (coverLoss_residue k f hgeo).choose_spec

universe v

variable (l : Type v) [Field l] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (ψ : U ⟶ V) [IsDominant ψ] [IsFinite ψ] [ψ.IsOver (Spec (.of l))]
  (hψ : ¬ Separable ψ → GeometricallyIntegral (U ↘ Spec (.of l)))

/-- The higher odd derivatives determine R without knowing either inseparable degree. -/
theorem coverResidue_eq (h : SameHigherOdd (coverLoss k f hgeo) (coverLoss l ψ hψ)) :
    coverResidue k f hgeo = coverResidue l ψ hψ :=
  h.residue_eq (coverLoss_analytic k f hgeo) (coverLoss_analytic l ψ hψ)
    (coverResidue_spec k f hgeo) (coverResidue_spec l ψ hψ)

end Ramification.Curve
