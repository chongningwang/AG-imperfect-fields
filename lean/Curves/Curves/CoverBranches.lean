/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.DifferentFormula
public import Curves.BranchLocalization

/-! # Branches of a finite cover at a point -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]

/-- The map induced on closed points of a finite morphism. -/
def onClosed (x : closedPoints X) : closedPoints Y :=
  ⟨f x.val, mem_closedPoints_iff.mpr (by
    simpa using f.isClosedMap _ (mem_closedPoints_iff.mp x.property))⟩

/-- Every point of the fiber over a closed point is closed. -/
def closedFiberEquiv (y : closedPoints Y) :
    {x : closedPoints X // onClosed f x = y} ≃ {x : X // f x = y.val} where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  invFun x := by
    have hc := (mem_closedPoints_iff.mp y.property).preimage f.continuous
    have : DiscreteTopology (f ⁻¹' {y.val}) :=
      isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton y.val)
    have hx := hc.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_singleton (x := (⟨x.val, x.property⟩ : f ⁻¹' {y.val})))
    rw [Set.image_singleton] at hx
    exact ⟨⟨x.val, mem_closedPoints_iff.mpr hx⟩, Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_closedFiber (y : closedPoints Y) :
    Finite {x : closedPoints X // onClosed f x = y} := by
  have : Finite {x : X // f x = y.val} := (f.finite_preimage_singleton y.val).to_subtype
  exact Finite.of_equiv _ (closedFiberEquiv f y).symm

private theorem affineFiber {U : Y.Opens} (hu : IsAffineOpen U) (y : U) :
    letI := (f.app U).hom.toAlgebra
    ∃ e : {x : X // f x = y.val} ≃ (hu.primeIdealOf y).asIdeal.primesOver Γ(X, f ⁻¹ᵁ U),
      ∀ x, (e x).val = ((hu.preimage f).primeIdealOf
        ⟨x.val, show f x.val ∈ U from x.property.symm ▸ y.property⟩).asIdeal := by
  let _ := (f.app U).hom.toAlgebra
  let hv := hu.preimage f
  let g (x : f ⁻¹ᵁ U) : U := ⟨f x.val, x.property⟩
  have h (x : f ⁻¹ᵁ U) : (hv.primeIdealOf x).asIdeal.under Γ(Y, U) =
      (hu.primeIdealOf (g x)).asIdeal := by
    have he := IsAffineOpen.comap_primeIdealOf_appLE (f := f) U hu _ hv le_rfl x.property
    rw [Scheme.Hom.appLE_eq_app] at he
    exact congrArg PrimeSpectrum.asIdeal he
  let t (x : {x : X // f x = y.val}) : f ⁻¹ᵁ U :=
    ⟨x.val, show f x.val ∈ U from x.property.symm ▸ y.property⟩
  let i (x : {x : X // f x = y.val}) :
      (hu.primeIdealOf y).asIdeal.primesOver Γ(X, f ⁻¹ᵁ U) :=
    ⟨(hv.primeIdealOf (t x)).asIdeal, inferInstance, ⟨by
      rw [h, show g (t x) = y from Subtype.ext x.property]⟩⟩
  suffices hi : Function.Bijective i from ⟨Equiv.ofBijective i hi, fun _ ↦ rfl⟩
  constructor
  · intro x z he
    have ht : t x = t z := hv.isoSpec.hom.homeomorph.injective
      (PrimeSpectrum.ext (congrArg Subtype.val he))
    exact Subtype.ext (congrArg (fun a : f ⁻¹ᵁ U ↦ a.val) ht)
  · intro q
    obtain ⟨x, hx⟩ := hv.isoSpec.hom.homeomorph.surjective
      (⟨q.val, q.property.1⟩ : PrimeSpectrum Γ(X, f ⁻¹ᵁ U))
    have he : (hv.primeIdealOf x).asIdeal = q.val := congrArg PrimeSpectrum.asIdeal hx
    have hy : g x = y := by
      apply hu.isoSpec.hom.homeomorph.injective
      apply PrimeSpectrum.ext
      change (hu.primeIdealOf (g x)).asIdeal = (hu.primeIdealOf y).asIdeal
      exact (h x).symm.trans ((congrArg (Ideal.under Γ(Y, U)) he).trans q.property.2.over.symm)
    exact ⟨⟨x.val, congrArg Subtype.val hy⟩, Subtype.ext he⟩

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [f.IsOver (Spec (.of k))]

omit [IsFinite f] in
private theorem degree_stalk (x : X) :
    letI := (f.stalkMap x).hom.toAlgebra
    Module.finrank k (Y.residueField (f x)) *
      (maximalIdeal (X.presheaf.stalk x)).inertiaDeg (Y.presheaf.stalk (f x)) =
      Module.finrank k (X.residueField x) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  rw [TauCeti.IsLocalRing.inertiaDeg_maximalIdeal]
  let A := Y.presheaf.stalk (f x)
  let T := X.presheaf.stalk x
  have : IsScalarTower k (ResidueField A) (ResidueField T) :=
    .of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  exact Module.finrank_mul_finrank k (ResidueField A) (ResidueField T)

variable [IsIntegral X] [IsDominant f]

private theorem branch_stalk {U : Y.Opens} (hu : IsAffineOpen U) (y : Y) (hy : y ∈ U)
    (x : X) (hx : f x = y) (hx' : x ∈ f ⁻¹ᵁ U) {B : Type u} [CommRing B]
    [Algebra (Y.presheaf.stalk y) B] [Algebra Γ(X, f ⁻¹ᵁ U) B]
    [Algebra B X.functionField] [Algebra Γ(Y, U) B] (w : Ideal B) [w.IsMaximal]
    (hw : w.under Γ(X, f ⁻¹ᵁ U) = ((hu.preimage f).primeIdealOf ⟨x, hx'⟩).asIdeal) :
    letI : Nonempty U := ⟨⟨y, hy⟩⟩
    letI := (f.app U).hom.toAlgebra
    letI := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : U)
    let M := Algebra.algebraMapSubmonoid Γ(X, f ⁻¹ᵁ U)
      (hu.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    IsScalarTower Γ(Y, U) (Y.presheaf.stalk y) B →
    IsLocalization M B → IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) B →
    IsScalarTower Γ(X, f ⁻¹ᵁ U) B X.functionField →
    (∃ _ : Algebra B (X.presheaf.stalk x), IsScalarTower B (X.presheaf.stalk x)
      X.functionField ∧ IsLocalization.AtPrime (X.presheaf.stalk x) w) ∧
    Module.finrank k (Y.residueField y) * w.inertiaDeg (Y.presheaf.stalk y) =
      Module.finrank k (X.residueField x) := by
  subst y
  have : Nonempty U := ⟨⟨f x, hy⟩⟩
  let _ := (f.app U).hom.toAlgebra
  let R := Γ(Y, U)
  let S := Γ(X, f ⁻¹ᵁ U)
  let A := Y.presheaf.stalk (f x)
  let T := X.presheaf.stalk x
  let _ := X.presheaf.algebra_section_stalk (⟨x, hx'⟩ : f ⁻¹ᵁ U)
  let _ := Y.presheaf.algebra_section_stalk (⟨f x, hy⟩ : U)
  intro M h₀ hM h₁ h₂
  have : IsLocalization.AtPrime T (w.under S) := by
    convert! (hu.preimage f).isLocalization_stalk ⟨x, hx'⟩ using 1
  obtain ⟨a, ha, hw'⟩ := exists_branchLocalization (T := T) M w
  have : IsScalarTower S T X.functionField :=
    .of_algebraMap_eq fun s ↦ (X.algebraMap_germ_eq_germToFunctionField hx' s).symm
  have ht : IsScalarTower B T X.functionField := tower_of_localization M
  refine ⟨⟨a, ht, hw'⟩, ?_⟩
  let _ := (f.stalkMap x).hom.toAlgebra
  let _ := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A T := .of_algebraMap_eq fun r ↦ (f.germ_stalkMap_apply U x hy r).symm
  have := IsScalarTower.to₁₃₄ R S B T
  have := hu.isLocalization_stalk ⟨f x, hy⟩
  have : IsScalarTower A B T := tower_of_localization (hu.primeIdealOf ⟨f x, hy⟩).asIdeal.primeCompl
  have := IsLocalization.AtPrime.liesOver_maximalIdeal T w
  have he := Ideal.inertiaDeg_tower (R := A) w (maximalIdeal T)
  rw [inertiaDeg_localization w, mul_one] at he
  exact (congrArg (Module.finrank k (Y.residueField (f x)) * ·) he.symm).trans (degree_stalk f k x)

variable [IsIntegral Y] [IsNormalScheme X]

/-- The branches over a closed point correspond to the closed points above it. Their
local rings agree inside the function field, and their residue degrees multiply. -/
theorem exists_branchEquiv (y : closedPoints Y) :
    letI := localAction f y.val
    let A := Y.presheaf.stalk y.val
    let B := integralClosure A X.functionField
    ∃ e : {x : closedPoints X // onClosed f x = y} ≃ (maximalIdeal A).primesOver B,
      ∀ x, (∃ _ : Algebra B (X.presheaf.stalk x.val.val),
        IsScalarTower B (X.presheaf.stalk x.val.val) X.functionField ∧
        IsLocalization.AtPrime (X.presheaf.stalk x.val.val) (e x).val) ∧
      Module.finrank k (Y.residueField y.val) * (e x).val.inertiaDeg A =
        Module.finrank k (X.residueField x.val.val) := by
  obtain ⟨U, hu, hy, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y.val)
  let z : U := ⟨y.val, hy⟩
  have : Nonempty U := ⟨z⟩
  let _ := localAction f y.val
  let _ := (f.app U).hom.toAlgebra
  let _ := ((X.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
  let _ := Y.presheaf.algebra_section_stalk z
  let R := Γ(Y, U)
  let S := Γ(X, f ⁻¹ᵁ U)
  let A := Y.presheaf.stalk y.val
  let B := integralClosure A X.functionField
  let p := (hu.primeIdealOf z).asIdeal
  have : IsScalarTower R S X.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A X.functionField :=
    .of_algebraMap_eq fun a ↦ by
      change X.germToFunctionField _ (f.app U a) = f.functionFieldMap
        (algebraMap A Y.functionField (Y.presheaf.germ U _ hy a))
      rw [Y.algebraMap_germ_eq_germToFunctionField hy]
      exact (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) a).symm
  have := functionField_isFractionRing_of_isAffineOpen X _ (hu.preimage f)
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen (hu.preimage f)
  have : Module.Finite R S := f.finite_app U hu
  have : IsIntegralClosure S R X.functionField := .of_isIntegrallyClosed _ _ _
  have := hu.isLocalization_stalk z
  obtain ⟨i, hi, hi'⟩ := exists_localLatticeMap (S := S) (A := A) (L := X.functionField)
    p.primeCompl
  let _ := i.toRingHom.toAlgebra
  have h₁ : IsScalarTower R S B := .of_algebraMap_eq fun r ↦ (i.commutes r).symm
  have h₂ : IsScalarTower S B X.functionField := .of_algebraMap_eq fun s ↦ (hi s).symm
  have hm : IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) B :=
    isLocalizedModule_iff_isLocalization.mp hi'
  obtain ⟨e, he⟩ := affineFiber f hu z
  let l := localPrimesEquiv (A := A) (S := S) (B := B) p
  let g := (closedFiberEquiv f y).trans (e.trans l.symm)
  refine ⟨g, fun x ↦ ?_⟩
  let t := closedFiberEquiv f y x
  have hw : (g x).val.under S = (e t).val := congrArg Subtype.val (l.apply_symm_apply (e t))
  have := Ideal.IsMaximal.of_liesOver_isMaximal (g x).val (maximalIdeal A)
  exact branch_stalk f k hu y.val hy t.val t.property
    (show f t.val ∈ U from t.property.symm ▸ hy) (g x).val (hw.trans (he t)) inferInstance hm h₁ h₂

/-- Any prime whose localization gives the prescribed stalk inside the function field is
the prime picked by the fiber equivalence. In particular the choice of chart is immaterial. -/
theorem branch_eq_of_localization (y : closedPoints Y) (x : {x // onClosed f x = y}) :
    letI := localAction f y.val
    let A := Y.presheaf.stalk y.val
    let B := integralClosure A X.functionField
    let T := X.presheaf.stalk x.val.val
    ∀ q : (maximalIdeal A).primesOver B, ∀ [Algebra B T], IsScalarTower B T X.functionField →
      IsLocalization.AtPrime T q.val → (exists_branchEquiv f k y).choose x = q := by
  let _ := localAction f y.val
  intro A B T q a ha hq
  let e := (exists_branchEquiv f k y).choose
  have h : (maximalIdeal T).comap (algebraMap B T) = q.val :=
    IsLocalization.AtPrime.under_maximalIdeal T q.val
  let i := algebraMap B T
  have hi (b : B) : algebraMap T X.functionField (i b) = algebraMap B X.functionField b :=
    (IsScalarTower.algebraMap_apply B T X.functionField b).symm
  obtain ⟨a', ha', he⟩ := ((exists_branchEquiv f k y).choose_spec x).1
  have heq : algebraMap B T = i := by
    ext b
    apply IsFractionRing.injective T X.functionField
    exact (IsScalarTower.algebraMap_apply B T X.functionField b).symm.trans (hi b).symm
  apply Subtype.ext
  have h' : (maximalIdeal T).comap (algebraMap B T) = (e x).val :=
    IsLocalization.AtPrime.under_maximalIdeal T (e x).val
  rw [heq] at h'
  exact h'.symm.trans h

end Curves.Cover
