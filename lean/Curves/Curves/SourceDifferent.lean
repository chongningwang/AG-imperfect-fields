/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.CoverBranches

/-! # The different formula on the source of a finite separable cover -/

@[expose] public section
noncomputable section

open IsDedekindDomain IsLocalRing
open scoped AdicCompletionExtension

namespace Curves.Different

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- Multiplicity of the different at one branch of the integral closure. -/
def branchExponent (q : (maximalIdeal A).primesOver (integralClosure A L)) : ℕ :=
  let B := integralClosure A L
  haveI := IsIntegralClosure.isDedekindDomain A K L B
  haveI := FaithfulSMul.of_field_isFractionRing A B K L
  haveI : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective A B)
  multiplicity q.val (differentIdeal A B)

/-- Computing the branch exponent after completing both valuation rings gives the same
integer. -/
theorem completed_exponent (q : (maximalIdeal A).primesOver (integralClosure A L)) :
    let B := integralClosure A L
    haveI := IsIntegralClosure.isDedekindDomain A K L B
    haveI := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
    haveI := FaithfulSMul.of_field_isFractionRing A B K L
    haveI : Module.IsTorsionFree A B :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective A B)
    let v := IsDiscreteValuationRing.maximalIdeal A
    let w : HeightOneSpectrum B := ⟨q.val, q.property.1,
      Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
    haveI : w.asIdeal.LiesOver v.asIdeal := q.property.2
    exponent (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) =
      branchExponent A K L q := by
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective A B)
  let v := IsDiscreteValuationRing.maximalIdeal A
  let w : HeightOneSpectrum B := ⟨q.val, q.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
  have : w.asIdeal.LiesOver v.asIdeal := q.property.2
  exact HeightOneSpectrum.multiplicity_differentIdeal_adicCompletionIntegers
    (K := K) (L := L) v w

theorem branchSum_eq :
    branchSum A K L =
      ∑ᶠ q : (maximalIdeal A).primesOver (integralClosure A L),
        branchExponent A K L q * q.val.inertiaDeg A := by
  let B := integralClosure A L
  have := FaithfulSMul.of_field_isFractionRing A B K L
  let v := IsDiscreteValuationRing.maximalIdeal A
  let e : {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal} ≃
      (maximalIdeal A).primesOver B :=
    { toFun := fun w ↦ ⟨w.val.asIdeal, w.val.isPrime, w.property⟩
      invFun := fun q ↦ ⟨⟨q.val, q.property.1,
        Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩, q.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact finsum_comp_equiv (f := fun q ↦ branchExponent A K L q * q.val.inertiaDeg A) e

end Curves.Different

open AlgebraicGeometry.Scheme.Modules
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory MonoidalClosed

universe u

namespace Curves.Cover

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [IsNormalScheme X]
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
  [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)] (f : X ⟶ Y) [IsDominant f] [IsFinite f]
  [f.IsOver (Spec (.of k))]

/-- The different exponent at a closed point of the source. -/
def differentExponent (hs : Separable f) (x : closedPoints X) : ℕ :=
  let y := onClosed f x
  letI := localAction f y.val
  letI := f.functionFieldMap.hom.toAlgebra
  haveI : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  haveI := flat k f
  haveI := finiteExtension f
  haveI : Algebra.IsSeparable Y.functionField X.functionField := hs
  haveI := closedPoint_dvr k y
  Different.branchExponent (Y.presheaf.stalk y.val) Y.functionField X.functionField
    ((exists_branchEquiv f k y).choose ⟨x, rfl⟩)

/-- The exponent can be computed using any prime inducing the correct local ring
inside the source function field. -/
theorem differentExponent_eq_of_localization (hs : Separable f) (x : closedPoints X) :
    let y := onClosed f x
    letI := localAction f y.val
    letI := f.functionFieldMap.hom.toAlgebra
    haveI : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
      .of_algebraMap_eq fun _ ↦ rfl
    haveI := flat k f
    haveI := finiteExtension f
    haveI : Algebra.IsSeparable Y.functionField X.functionField := hs
    haveI := closedPoint_dvr k y
    let A := Y.presheaf.stalk y.val
    let B := integralClosure A X.functionField
    let T := X.presheaf.stalk x.val
    ∀ q : (maximalIdeal A).primesOver B, ∀ [Algebra B T], IsScalarTower B T X.functionField →
      IsLocalization.AtPrime T q.val → differentExponent k f hs x =
        Different.branchExponent A Y.functionField X.functionField q := by
  intro y A B T q a ha hq
  have he := branch_eq_of_localization f k y ⟨x, rfl⟩ q ha hq
  subst q
  rfl

/-- The degree-weighted contribution over a base point is the sum of the absolute
degree-weighted exponents at the source points above it. -/
theorem differentAt_eq_fiber (hs : Separable f) (y : closedPoints Y) :
    Module.finrank k (Y.residueField y.val) * differentAt k f hs y =
      ∑ᶠ x : {x : closedPoints X // onClosed f x = y},
        Module.finrank k (X.residueField x.val.val) * differentExponent k f hs x.val := by
  classical
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := closedPoint_dvr k y
  let e := (exists_branchEquiv f k y).choose
  have := finite_closedFiber f y
  let _ := Fintype.ofFinite {x : closedPoints X // onClosed f x = y}
  unfold differentAt
  erw [Different.branchSum_eq, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  erw [mul_comm (Different.branchExponent ..), ← mul_assoc,
    ((exists_branchEquiv f k y).choose_spec x).2]
  congr 1
  obtain ⟨x, rfl⟩ := x
  rfl

/-- Only finitely many source points have nonzero different exponent. -/
theorem differentExponent_finite_support (hs : Separable f) :
    (Function.support (differentExponent k f hs)).Finite := by
  classical
  have hf := (differentAt_finite_support k f hs).preimage' (f := onClosed f)
    fun y _ ↦ Set.finite_coe_iff.mp (finite_closedFiber f y)
  apply hf.subset
  intro x hx
  change differentAt k f hs (onClosed f x) ≠ 0
  intro h
  let y := onClosed f x
  have := finite_closedFiber f y
  let _ := Fintype.ofFinite {z : closedPoints X // onClosed f z = y}
  have he := (differentAt_eq_fiber k f hs y).symm
  rw [finsum_eq_sum_of_fintype, h, mul_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at he
  have hz := he ⟨x, rfl⟩ (Finset.mem_univ _)
  have := finite_residueField k x
  exact hx ((mul_eq_zero.mp hz).resolve_left (Module.finrank_pos.ne'))

private theorem finsum_fibers {α β M : Type*} [AddCommMonoid M]
    (g : α → β) (w : α → M) (hw : (Function.support w).Finite) :
    (∑ᶠ y : β, ∑ᶠ x : {x // g x = y}, w x.val) = ∑ᶠ x, w x := by
  classical
  let s := hw.toFinset
  have h (x : α) (hx : w x ≠ 0) : x ∈ s := hw.mem_toFinset.mpr hx
  rw [finsum_eq_sum_of_support_subset _ (s := s.image g) ?_,
    finsum_eq_sum_of_support_subset w (s := s) (fun x ↦ h x)]
  · refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := g) (s := s)
      (fun i hi ↦ Finset.mem_image_of_mem g hi) w)
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_subtype_eq_sum_filter]
    exact finsum_eq_sum_of_support_subset _ fun x hx ↦ Finset.mem_subtype.mpr (h x.val hx)
  · intro y hy
    by_contra hn
    exact hy (finsum_eq_zero_of_forall_eq_zero fun x ↦ by
      by_contra hx
      exact hn (Finset.mem_image.mpr ⟨x.val, h x.val hx, x.property⟩))

/-- The trace Euler characteristic identity indexed by closed points of the source,
including the absolute residue degree at each point. -/
theorem euler_sub_eq_source_different (hs : Separable f) :
    eulerCharBelow k Y ((ihom (functions f)).obj (𝟙_ Y.Modules)) 2 -
      eulerCharBelow k X (𝟙_ X.Modules) 2 =
      ∑ᶠ x : closedPoints X, (Module.finrank k (X.residueField x.val) : ℤ) *
        differentExponent k f hs x := by
  classical
  rw [euler_sub_eq_different k f hs, ← finsum_fibers (onClosed f) _ ?_]
  · refine finsum_congr fun y ↦ ?_
    have := finite_closedFiber f y
    let _ := Fintype.ofFinite {x : closedPoints X // onClosed f x = y}
    rw [← Nat.cast_mul, differentAt_eq_fiber, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Nat.cast_sum]
    simp only [Nat.cast_mul]
  · apply (differentExponent_finite_support k f hs).subset
    intro x hx h
    exact hx (by simp [h])

end Curves.Cover
