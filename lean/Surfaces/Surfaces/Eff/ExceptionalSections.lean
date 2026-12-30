/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExceptionalLayers

/-! # Sections of twists on the exceptional divisor -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules Scheme.IdealSheafData MonoidalCategory

namespace Surfaces.Eff

universe u

variable {X Y W : Scheme.{u}} {k : Type u} [Field k]

private theorem unitor_mul {C : Type*} [Category* C] [MonoidalCategory C]
    {A B : C} (f : A ⟶ 𝟙_ C) (g : B ⟶ 𝟙_ C) :
    A ◁ g ≫ (ρ_ A).hom ≫ f = (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom := by
  rw [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality]

private theorem tensor_kernel {A B : X.IdealSheafData}
    (a : A.IsEffectiveCartier) (b : B.IsEffectiveCartier) (s : Γ(A.sheaf, ⊤)) :
    ((ρ_ A.sheaf).inv ≫ A.sheaf ◁ B.toPushforwardSubscheme).app ⊤ s = 0 ↔
      A.sheafι.app ⊤ s ∈ (A * B).sections ⊤ := by
  have lf : A.sheaf.IsLocallyFree := by rw [← a.toInvertibleSheaf_obj]; infer_instance
  have ft : A.sheaf.IsFiniteType := by rw [← a.toInvertibleSheaf_obj]; infer_instance
  have := iso_sheafMul A b
  have eq : A.sheaf ◁ B.sheafι ≫ (ρ_ A.sheaf).hom ≫ A.sheafι =
      A.sheafMul B ≫ (A * B).sheafι := by
    rw [sheafMul_sheafι]
    exact unitor_mul (C := X.Modules) A.sheafι B.sheafι
  have ev (t : Γ(A.sheaf ⊗ B.sheaf, ⊤)) :
      A.sheafι.app ⊤ ((ρ_ A.sheaf).hom.app ⊤ ((A.sheaf ◁ B.sheafι).app ⊤ t)) =
        (A * B).sheafι.app ⊤ ((A.sheafMul B).app ⊤ t) := by
    have h := congrArg (fun f ↦ f.app ⊤ t) eq
    erw [Hom.comp_app, Hom.comp_app, Hom.comp_app] at h
    exact h
  have cancel : (ρ_ A.sheaf).hom.app ⊤ ((ρ_ A.sheaf).inv.app ⊤ s) = s := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id]
    rfl
  rw [Hom.comp_app, ConcreteCategory.comp_apply]
  refine (exact_sections (B.shortExact_tensor_toPushforwardSubscheme A.sheaf)
    ((ρ_ A.sheaf).inv.app ⊤ s)).trans ?_
  constructor
  · rintro ⟨t, ht⟩
    change (A.sheaf ◁ B.sheafι).app ⊤ t = _ at ht
    have h := ev t
    rw [ht, cancel] at h
    rw [h]
    exact (A * B).sheafι_app_mem _ _
  · intro hs
    obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso ((A.sheafMul B).app ⊤)).surjective
      ((A * B).sectionMk _ hs)
    refine ⟨t, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso ((ρ_ A.sheaf).hom.app ⊤)).injective
    apply A.sheafι_app_injective ⊤
    change A.sheafι.app ⊤ ((ρ_ A.sheaf).hom.app ⊤ ((A.sheaf ◁ B.sheafι).app ⊤ t)) = _
    rw [ev, ht, cancel]
    exact (A * B).sheafι_app_sectionMk _ hs

noncomputable abbrev topRestriction (f : X ⟶ Y) : Γ(Y, ⊤) ⟶ Γ(X, ⊤) := f.app ⊤

theorem cartier_sections_exact {A B : X.IdealSheafData}
    (a : A.IsEffectiveCartier) (b : B.IsEffectiveCartier)
    (van : Subsingleton (Cohomology (A * B).sheaf 1)) :
    let P := (pullback B.subschemeι).obj A.sheaf
    let _ : Module Γ(X, ⊤) Γ(P, ⊤) := Module.compHom _ (topRestriction B.subschemeι).hom
    ∃ r : Γ(A.sheaf, ⊤) →ₗ[Γ(X, ⊤)] Γ(P, ⊤), Function.Surjective r ∧
      ∀ s, r s = 0 ↔ A.sheafι.app ⊤ s ∈ (A * B).sections ⊤ := by
  intro P modX
  have lf : A.sheaf.IsLocallyFree := by rw [← a.toInvertibleSheaf_obj]; infer_instance
  have ft : A.sheaf.IsFiniteType := by rw [← a.toInvertibleSheaf_obj]; infer_instance
  have := iso_sheafMul A b
  let e := (cohomologyFunctor _ 1).mapIso (asIso (A.sheafMul B))
  have sur := B.surjective_tensorRestriction_of_subsingleton_cohomology_one A.sheaf
    (@Equiv.subsingleton _ _ e.addCommGroupIsoToAddEquiv.toEquiv van)
  obtain ⟨p⟩ := pushed_restriction B a.toInvertibleSheaf
  rw [InvertibleSheaf.pullback_obj_obj, a.toInvertibleSheaf_obj] at p
  have bij := ConcreteCategory.bijective_of_isIso (p.hom.app ⊤)
  let g := (ρ_ A.sheaf).inv ≫ A.sheaf ◁ B.toPushforwardSubscheme
  refine ⟨⟨((p.hom.app ⊤).hom.comp (g.app ⊤).hom).toAddHom, fun r s ↦
    (g ≫ p.hom).app_smul (U := ⊤) r s⟩, bij.surjective.comp sur, fun s ↦ ?_⟩
  exact (map_eq_zero_iff (p.hom.app ⊤).hom bij.injective).trans (tensor_kernel a b s)

private theorem chart_sections {R : CommRingCat.{u}} (φ : R ⟶ Γ(X, ⊤)) [IsIso φ]
    (I : Ideal R) (A : X.IdealSheafData) (mem : ∀ x, x ∈ I ↔ φ x ∈ A.sections ⊤) :
    let _ : Module R Γ(A.sheaf, ⊤) := Module.compHom _ φ.hom
    ∃ g : I →ₗ[R] Γ(A.sheaf, ⊤), Function.Surjective g ∧
      ∀ x, A.sheafι.app ⊤ (g x) = φ x.val := by
  intro modR
  let g (x : I) := A.sectionMk (φ x.val) ((mem _).mp x.property)
  have val (x : I) : A.sheafι.app ⊤ (g x) = φ x.val := A.sheafι_app_sectionMk _ _
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, ?_, val⟩
  · intro x y
    apply A.sheafι_app_injective ⊤
    rw [val, map_add, val, val]
    exact map_add φ.hom x.val y.val
  · intro r x
    apply A.sheafι_app_injective ⊤
    change A.sheafι.app ⊤ (g (r • x)) = A.sheafι.app ⊤ (φ r • g x)
    erw [val, A.sheafι.app_smul (U := ⊤) (φ r) (g x), val]
    exact map_mul φ.hom r x.val
  · intro s
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso φ).surjective (A.sheafι.app ⊤ s)
    have h : x ∈ I := (mem x).mpr (hx.symm ▸ A.sheafι_app_mem ⊤ s)
    exact ⟨⟨x, h⟩, A.sheafι_app_injective ⊤ ((val ⟨x, h⟩).trans hx)⟩

/-- The degree n piece of the associated graded ring, as a module over the base. -/
abbrev PowerLayer {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) :=
  ↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))

variable {R : Type u} [CommRing R]

theorem PowerLayer.zero (I : Ideal R) : Nonempty (PowerLayer I 0 ≃ₗ[R] R ⧸ I) := by
  let q := (Ideal.Quotient.mkₐ R I).toLinearMap.comp (I ^ 0).subtype
  have sur : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨⟨x, by simp⟩, rfl⟩
  have eq : Submodule.comap (I ^ 0).subtype (I ^ (0 + 1)) = LinearMap.ker q := by
    ext x
    change x.val ∈ I ^ (0 + 1) ↔ Ideal.Quotient.mk I x.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
  exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans (LinearMap.quotKerEquivOfSurjective q sur)⟩

theorem PowerLayer.one (I : Ideal R) : Nonempty (PowerLayer I 1 ≃ₗ[R] I.Cotangent) := by
  suffices ∀ J : Ideal R, J = I →
      Nonempty ((↥J ⧸ Submodule.comap J.subtype (I ^ 2)) ≃ₗ[R] I.Cotangent) from
    this (I ^ 1) (pow_one I)
  intro J h
  subst J
  have eq : Submodule.comap I.subtype (I ^ 2) = LinearMap.ker I.toCotangent := by
    ext x
    exact (I.toCotangent_eq_zero x).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans
    (LinearMap.quotKerEquivOfSurjective I.toCotangent I.toCotangent_surjective)⟩

theorem PowerLayer.smul_eq_zero {I : Ideal R} {n : ℕ} {r : R} (hr : r ∈ I)
    (x : PowerLayer I n) : r • x = 0 := by
  obtain ⟨x, rfl⟩ := (Submodule.comap (I ^ n).subtype (I ^ (n + 1))).mkQ_surjective x
  rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change r * x.val ∈ I ^ (n + 1)
  rw [pow_succ']
  exact Ideal.mul_mem_mul hr x.property

theorem cartier_power_layer {R : CommRingCat.{u}} (φ : R ⟶ Γ(X, ⊤)) [IsIso φ]
    (I : Ideal R) {B : X.IdealSheafData} (b : B.IsEffectiveCartier)
    (mem : ∀ n : ℕ, ∀ x, x ∈ I ^ n ↔ φ x ∈ (B ^ n).sections ⊤)
    (n : ℕ) (van : Subsingleton (Cohomology (B ^ (n + 1)).sheaf 1)) :
    let P := (pullback B.subschemeι).obj (B ^ n).sheaf
    let _ : Module R Γ(P, ⊤) :=
      Module.compHom _ ((topRestriction B.subschemeι).hom.comp φ.hom)
    Nonempty (PowerLayer I n ≃ₗ[R] Γ(P, ⊤)) := by
  intro P modR
  rw [pow_succ] at van
  let _ : Module R Γ((B ^ n).sheaf, ⊤) := Module.compHom _ φ.hom
  let _ : Module Γ(X, ⊤) Γ(P, ⊤) := Module.compHom _ (topRestriction B.subschemeι).hom
  obtain ⟨g, sur, val⟩ := chart_sections φ (I ^ n) (B ^ n) (mem n)
  obtain ⟨r, onto, ker⟩ := cartier_sections_exact (TauCeti.isEffectiveCartier_pow b n) b van
  let q : ↥(I ^ n) →ₗ[R] Γ(P, ⊤) :=
    { toFun := fun x ↦ r (g x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [g.map_smul]
        exact r.map_smul (φ c) (g x) }
  have eq : Submodule.comap (I ^ n).subtype (I ^ (n + 1)) = LinearMap.ker q := by
    ext x
    change x.val ∈ I ^ (n + 1) ↔ r (g x) = 0
    rw [ker, val, ← pow_succ, mem]
    rfl
  exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans
    (LinearMap.quotKerEquivOfSurjective q (onto.comp sur))⟩

variable {base : Y ⟶ Spec (.of k)}

/-- Sections on the exceptional divisor of the blowup of a reduced center,
as a module on an affine open of the base. -/
theorem RationalModel.exceptional_sections (h : RationalModel base)
    [IsReduced W] (i : W ⟶ Y) [QuasiCompact i] (nz : i.ker ≠ ⊥)
    (U : Y.affineOpens) (n : ℕ) :
    let I := i.ker
    let f := I.blowupToBase
    let B := (I.comap f).comap (f ⁻¹ᵁ U.val).ι
    let P := (pullback B.subschemeι).obj (B ^ n).sheaf
    let _ : Module Γ(Y, U.val) Γ(P, ⊤) :=
      Module.compHom _ ((topRestriction B.subschemeι).hom.comp (chartMap f U).hom)
    Nonempty (PowerLayer (I.ideal U) n ≃ₗ[Γ(Y, U.val)] Γ(P, ⊤)) := by
  intro I f B
  obtain ⟨m, z⟩ := h.blowup i nz
  let _ : Y.Over (Spec (.of k)) := ⟨base⟩
  let _ : I.blowup.Over (Spec (.of k)) := ⟨f ≫ base⟩
  have := h.integral
  have := h.normal
  have := z.integral
  have := z.normal
  have : IsProper (Y ↘ Spec (.of k)) := h.proper
  have : IsProper (I.blowup ↘ Spec (.of k)) := z.proper
  have := isNoetherian_of_finiteType (I.blowup ↘ Spec (.of k))
  have := Modification.contraction f
  have := chartMap_iso f U
  let V := f ⁻¹ᵁ U.val
  have eff := I.isEffectiveCartier_comap_blowupToBase
  apply cartier_power_layer (chartMap f U) (I.ideal U) (eff.comap V.ι) _ n
  · have v := restrict_ideal_one _ V
      (rational_ideal_power_one (k := k) f z.ample h.dim h.rational I (n + 1) U.val U.property)
    rw [comap_pow] at v
    exact v
  · intro j x
    have eq := rational_center_powers (k := k) f z.ample h.dim h.rational i eff j
    have c := contracted_mem f U ((i.ker.comap f) ^ j) x
    rw [eq, comap_pow] at c
    exact c

/-- In particular the graded pieces of the point ideal give all exceptional twists. -/
theorem RationalModel.point_sections (h : RationalModel base) (y : Y) (cl : IsClosed {y})
    (U : Y.affineOpens) (n : ℕ) :
    let I := (Y.fromSpecResidueField y).ker
    let f := I.blowupToBase
    let B := (I.comap f).comap (f ⁻¹ᵁ U.val).ι
    let P := (pullback B.subschemeι).obj (B ^ n).sheaf
    let _ : Module Γ(Y, U.val) Γ(P, ⊤) :=
      Module.compHom _ ((topRestriction B.subschemeι).hom.comp (chartMap f U).hom)
    Nonempty (PowerLayer (I.ideal U) n ≃ₗ[Γ(Y, U.val)] Γ(P, ⊤)) := by
  let _ : Y.Over (Spec (.of k)) := ⟨base⟩
  have := h.integral
  have : IsProper (Y ↘ Spec (.of k)) := h.proper
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  exact h.exceptional_sections _ (point_center_nonzero (k := k) h.dim y cl) U n

/-- On any affine neighbourhood the point ideal cuts out exactly the residue field. -/
theorem point_quotient_residue (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    Nonempty ((Γ(Y, U.val) ⧸ (Y.fromSpecResidueField y).ker.ideal U) ≃+* Y.residueField y) := by
  let i := Y.fromSpecResidueField y
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp cl
  have top : i ⁻¹ᵁ U.val = ⊤ := by
    apply top_unique
    intro x _
    change Y.fromSpecResidueField y x ∈ U.val
    rwa [Scheme.fromSpecResidueField_apply]
  have e : Nonempty (Γ(Spec (Y.residueField y), i ⁻¹ᵁ U.val) ≃+* Y.residueField y) := by
    rw [top]
    let a := Scheme.ΓSpecIso (Y.residueField y)
    exact ⟨RingEquiv.ofBijective a.hom.hom (ConcreteCategory.bijective_of_isIso a.hom)⟩
  obtain ⟨p⟩ := e
  have sur : Function.Surjective (i.app U.val).hom := i.app_surjective U.val U.property
  exact ⟨((Ideal.quotEquivOfEq (i.ker_apply U)).trans
    (RingHom.quotientKerEquivOfSurjective sur)).trans p⟩

end Surfaces.Eff
