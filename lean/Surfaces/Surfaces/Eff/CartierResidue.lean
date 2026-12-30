/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SingularGeneration

/-! # Residue pairings for Cartier adjunction -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff

universe u

namespace CartierResidue

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

private theorem factor {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] (f : A →ₗ[k] B) (l : A →ₗ[k] k)
    (h : ∀ x, f x = 0 → l x = 0) : ∃ t : B →ₗ[k] k, t.comp f = l := by
  have le : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker l :=
    fun x hx ↦ h x (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
  obtain ⟨t, ht⟩ := LinearMap.exists_extend
    (LinearMap.liftOfSurjective f.surjective_rangeRestrict ⟨l, le⟩)
  refine ⟨t, ?_⟩
  ext x
  change (t.comp f.range.subtype) (f.rangeRestrict x) = _
  rw [ht, LinearMap.equivOfSurjective_apply]

variable {N : X.Modules} (tr : Cohomology N 2 →ₗ[k] k)
  (perfect : ∀ M : X.Modules, M.IsFinitePresentation →
    Function.Bijective (fun b : M ⟶ N ↦ tr.comp (cohomologyMapBaseLinear k X b 2)))

include perfect in
theorem extend {S : ShortComplex X.Modules} (ex : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] (a : S.X₁ ⟶ N)
    (zero : ∀ x, tr (cohomologyMap a 2 (cohomologyδ ex 1 2 rfl x)) = 0) :
    ∃ b : S.X₂ ⟶ N, S.f ≫ b = a := by
  obtain ⟨t, ht⟩ := factor (cohomologyMapBaseLinear k X S.f 2)
    (tr.comp (cohomologyMapBaseLinear k X a 2)) (by
      intro x hx
      rw [coe_cohomologyMapBaseLinear] at hx
      obtain ⟨y, rfl⟩ := (exact_cohomologyδ_cohomologyMap ex 1 2 rfl x).mp hx
      rw [LinearMap.comp_apply, coe_cohomologyMapBaseLinear]
      exact zero y)
  obtain ⟨b, hb⟩ := (perfect S.X₂ inferInstance).surjective t
  refine ⟨b, (perfect S.X₁ inferInstance).injective ?_⟩
  change tr.comp (cohomologyMapBaseLinear k X b 2) = t at hb
  rw [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, hb, ht]


section Pairing

variable {S : ShortComplex X.Modules} (ex : S.ShortExact)
  (t : Cohomology S.X₁ 2 →ₗ[k] k)
  (dual : ∀ A : X.Modules, A.IsFinitePresentation →
    Function.Bijective (fun b : A ⟶ S.X₁ ↦ t.comp (cohomologyMapBaseLinear k X b 2)))
  {M : X.Modules}

/-- The surface trace composed with the boundary of the divisor sequence. -/
noncomputable def pairing (b : M ⟶ S.X₃) : Cohomology M 1 →ₗ[k] k :=
  (t.comp (cohomologyδBaseLinear k X ex 1 2 rfl)).comp (cohomologyMapBaseLinear k X b 1)

theorem pairing_apply (b : M ⟶ S.X₃) (x : Cohomology M 1) :
    pairing ex t b x = t (cohomologyδ ex 1 2 rfl (cohomologyMap b 1 x)) := by
  rw [pairing, LinearMap.comp_apply, LinearMap.comp_apply, cohomologyδBaseLinear_apply,
    coe_cohomologyMapBaseLinear]

include dual in
theorem injective [IsNoetherian X] [M.IsFinitePresentation] [S.X₂.IsFinitePresentation]
    [S.X₃.IsFinitePresentation] (torsion : Subsingleton (M ⟶ S.X₂)) :
    Function.Injective (pairing ex t (M := M)) := by
  intro b c eq
  let d := b - c
  have zero : ∀ x, pairing ex t d x = 0 := by
    intro x
    have e := DFunLike.congr_fun eq x
    rw [pairing_apply, pairing_apply] at e
    have sub : cohomologyMap d 1 x = cohomologyMap b 1 x - cohomologyMap c 1 x := by
      have h := (cohomologyFunctor X 1).map_sub (f := b) (g := c)
      rw [cohomologyFunctor_map, cohomologyFunctor_map, cohomologyFunctor_map] at h
      exact ConcreteCategory.congr_hom h x
    rw [pairing_apply, sub, map_sub, map_sub, sub_eq_zero.mpr e]
  have := ex.epi_g
  have := ex.mono_f
  let p := pullback.fst d S.g
  let q := pullback.snd d S.g
  have comm : p ≫ d = q ≫ S.g := pullback.condition
  have fp : (Limits.pullback d S.g).IsFinitePresentation := by
    let e := (kernelIsKernel (biprod.desc d (-S.g))).conePointUniqueUpToIso
      (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct d S.g)
    exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e
      (show (kernel (biprod.desc d (-S.g))).IsFinitePresentation from inferInstance)
  have h : (ShortComplex.kernelSequence p).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  have z : (kernel.ι p ≫ q) ≫ S.g = 0 := by
    rw [Category.assoc, ← comm, kernel.condition_assoc, zero_comp]
  let a := ex.exact.lift _ z
  have ha : a ≫ S.f = kernel.ι p ≫ q := ex.exact.lift_f _ _
  let φ : ShortComplex.kernelSequence p ⟶ S := ShortComplex.Hom.mk a q d ha comm.symm
  have : (ShortComplex.kernelSequence p).X₁.IsFinitePresentation :=
    isFinitePresentation_kernel p
  have : (ShortComplex.kernelSequence p).X₂.IsFinitePresentation := fp
  obtain ⟨r, hr⟩ := extend t dual h a (by
    intro x
    rw [show a = φ.τ₁ from rfl, cohomologyδ_naturality h ex φ 1 2 rfl]
    exact (pairing_apply ex t d x).symm.trans (zero x))
  change Limits.pullback d S.g ⟶ S.X₁ at r
  have kill : kernel.ι p ≫ (q - r ≫ S.f) = 0 := by
    change kernel.ι p ≫ r = a at hr
    rw [Preadditive.comp_sub, ← Category.assoc, hr, ha, sub_self]
  have zq : q - r ≫ S.f = 0 := by
    have e : h.exact.desc _ kill = 0 := torsion.elim _ _
    exact (h.exact.g_desc _ kill).symm.trans (by rw [e, comp_zero]; rfl)
  apply sub_eq_zero.mp
  change d = 0
  rw [← cancel_epi p, comm, sub_eq_zero.mp zq, Category.assoc, S.zero, comp_zero, comp_zero]


include dual in
/-- A presentation whose first cohomology maps to zero suffices for surjectivity.
The transformation j is multiplication by the divisor ideal. The equivalences
e express the adjunction between twisting down and twisting up. -/
theorem surjective {D : X.Modules ⥤ X.Modules} (j : D ⟶ 𝟭 _)
    (e : ∀ A, (A ⟶ S.X₂) ≃ (D.obj A ⟶ S.X₁))
    (nat : ∀ {A B} (u : A ⟶ B) (v : B ⟶ S.X₂), e A (u ≫ v) = D.map u ≫ e B v)
    (inc : e S.X₁ S.f = j.app S.X₁)
    {P : ShortComplex X.Modules} (pres : P.ShortExact) [P.X₁.IsFinitePresentation]
    (ann : j.app P.X₃ = 0) (kill : ∀ x, cohomologyMap P.g 1 x = 0) :
    Function.Surjective (pairing ex t (M := P.X₃)) := by
  intro l
  obtain ⟨w, hw⟩ := factor (cohomologyδBaseLinear k X pres 1 2 rfl) l (by
    intro x hx
    rw [cohomologyδBaseLinear_apply] at hx
    obtain ⟨y, rfl⟩ := (exact_cohomologyMap_cohomologyδ pres 1 2 rfl x).mp hx
    rw [kill, map_zero])
  obtain ⟨a, ha⟩ := (dual P.X₁ inferInstance).surjective w
  change t.comp (cohomologyMapBaseLinear k X a 2) = w at ha
  have := pres.mono_f
  have := pres.epi_g
  have z : j.app P.X₂ ≫ P.g = 0 := by
    rw [← Functor.id_map P.g, ← j.naturality, ann, comp_zero]
  let i := pres.exact.lift _ z
  have hi : i ≫ P.f = j.app P.X₂ := pres.exact.lift_f _ _
  have left : D.map P.f ≫ i = j.app P.X₁ := by
    rw [← cancel_mono P.f, Category.assoc, hi, j.naturality, Functor.id_map]
  let b := (e P.X₂).symm (i ≫ a)
  have comm : a ≫ S.f = P.f ≫ b := by
    apply (e _).injective
    rw [nat, nat, inc, show e _ b = i ≫ a from (e _).apply_symm_apply _,
      ← Category.assoc, left, j.naturality, Functor.id_map]
  have zero : P.f ≫ b ≫ S.g = 0 := by rw [← Category.assoc, ← comm, Category.assoc,
    S.zero, comp_zero]
  let c := pres.exact.desc _ zero
  have hc : b ≫ S.g = P.g ≫ c := (pres.exact.g_desc _ _).symm
  let φ : P ⟶ S := ShortComplex.Hom.mk a b c comm hc
  refine ⟨c, ?_⟩
  ext x
  rw [pairing_apply, show c = φ.τ₃ from rfl, ← cohomologyδ_naturality pres ex φ 1 2 rfl,
    ← hw, ← ha, LinearMap.comp_apply, LinearMap.comp_apply, cohomologyδBaseLinear_apply,
    coe_cohomologyMapBaseLinear]

end Pairing
end CartierResidue

end Surfaces.Eff
