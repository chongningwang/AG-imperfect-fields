/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.BranchBase
public import Curves.ClosedIso
public import Ramification.EmbeddingIso
public import Ramification.Separable

/-! # The separable loss under isomorphisms of covers -/

@[expose] public section
noncomputable section

open IsLocalRing IsDedekindDomain AdicCompletion
open scoped AdicCompletionExtension

universe u

namespace Ramification.Dedekind

/-- An identification of the completed local rings over the original base stalk
preserves the normalized loss on the two branches. -/
theorem branchLoss_iso (A K L M : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Field M] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Algebra A M] [Algebra K M] [IsScalarTower A K M]
    [FiniteDimensional K M] [Algebra.IsSeparable K M]
    (r : (maximalIdeal A).primesOver (integralClosure A L))
    (s : (maximalIdeal A).primesOver (integralClosure A M))
    (T U : Type u) [CommRing T] [IsLocalRing T] [CommRing U] [IsLocalRing U]
    [Algebra (integralClosure A L) T] [Algebra (integralClosure A M) U]
    [IsLocalization.AtPrime T r.val] [IsLocalization.AtPrime U s.val]
    (e : AdicCompletion (maximalIdeal T) T ≃+* AdicCompletion (maximalIdeal U) U)
    (he : ∀ a : A, e (of _ T (algebraMap (integralClosure A L) T
      (algebraMap A (integralClosure A L) a))) =
      of _ U (algebraMap (integralClosure A M) U (algebraMap A (integralClosure A M) a))) :
    branchLoss A K L r = branchLoss A K M s := by
  let B := integralClosure A L
  let C := integralClosure A M
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := IsIntegralClosure.finite A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  have := IsIntegralClosure.isDedekindDomain A K M C
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K M C
  have := IsIntegralClosure.finite A K M C
  have := FaithfulSMul.of_field_isFractionRing A C K M
  let v := IsDiscreteValuationRing.maximalIdeal A
  let w : HeightOneSpectrum B := ⟨r.val, r.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot r.property⟩
  let z : HeightOneSpectrum C := ⟨s.val, s.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot s.property⟩
  have : w.asIdeal.LiesOver v.asIdeal := r.property.2
  have : z.asIdeal.LiesOver v.asIdeal := s.property.2
  let b := Curves.branchCompletionEquiv L w T
  let c := Curves.branchCompletionEquiv M z U
  refine separableLoss_iso (v.adicCompletionIntegers K) (v.adicCompletion K)
    (w.adicCompletion L) (z.adicCompletion M)
    (Curves.branchFieldIso K v w z (b.symm.trans (e.trans c)) ?_)
  intro a
  change c (e (b.symm _)) = _
  rw [← Curves.branchCompletionEquiv_of L w T, show b.symm (b _) = _ from b.symm_apply_apply _,
    he]
  exact Curves.branchCompletionEquiv_of M z U _

end Ramification.Dedekind

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Z Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (a : X ≅ Z) [a.hom.IsOver (Spec (.of k))]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)
  (g : Z ⟶ Y) [IsDominant g] [IsFinite g] [g.IsOver (Spec (.of k))] (ht : Separable g)

theorem separableLocalLoss_iso (fac : a.hom ≫ g = f) (x : closedPoints X) :
    separableLocalLoss k f hs x = separableLocalLoss k g ht (closedEquiv a x) := by
  subst f
  let z := closedEquiv a x
  let y := onClosed g z
  let f := a.hom ≫ g
  let _ := localAction g y.val
  let _ := localAction f y.val
  let _ := g.functionFieldMap.hom.toAlgebra
  let _ := f.functionFieldMap.hom.toAlgebra
  let A := Y.presheaf.stalk y.val
  have : IsScalarTower A Y.functionField Z.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A Y.functionField X.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := flat k g
  have := finiteExtension f
  have := finiteExtension g
  have : Algebra.IsSeparable Y.functionField Z.functionField := ht
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := Curves.closedPoint_dvr k y
  have := Curves.closedPoint_dvr k z
  have := Curves.closedPoint_dvr k x
  let r := (exists_branchEquiv g k y).choose ⟨z, rfl⟩
  let s := (exists_branchEquiv f k y).choose ⟨x, rfl⟩
  obtain ⟨b, hb, hr⟩ := ((exists_branchEquiv g k y).choose_spec ⟨z, rfl⟩).1
  obtain ⟨c, hc, hw⟩ := ((exists_branchEquiv f k y).choose_spec ⟨x, rfl⟩).1
  have hz : IsLocalRing (Z.presheaf.stalk z.val) := inferInstance
  have hx : IsLocalRing (X.presheaf.stalk x.val) := inferInstance
  refine (@Dedekind.branchLoss_iso A Y.functionField Z.functionField X.functionField
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r s
    (Z.presheaf.stalk z.val) (X.presheaf.stalk x.val) _ hz _ hx b c hr hw
    (Curves.Modification.completedIso k a.hom x.val).toRingEquiv ?_).symm
  intro t
  erw [@branch_stalk_action _ _ _ _ g _ z.val b hb t,
    @branch_stalk_action _ _ _ _ f _ x.val c hc t]
  exact (Curves.Modification.completedIso_of k a.hom x.val (g.stalkMap z.val t)).trans
    (congrArg (of (maximalIdeal (X.presheaf.stalk x.val)) (X.presheaf.stalk x.val))
      (ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp a.hom g x.val) t).symm)

theorem separableLoss_iso (fac : a.hom ≫ g = f) :
    separableLoss k f hs = separableLoss k g ht := by
  funext t
  simp only [separableLoss, ← nsmul_eq_mul]
  exact weighted_finsum_iso a k _ _ fun x ↦ congrFun
    (separableLocalLoss_iso k a f hs g ht fac x) t

end Ramification.Curve
