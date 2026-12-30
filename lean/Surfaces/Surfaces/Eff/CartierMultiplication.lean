/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RelationLift
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import all TauCeti.AlgebraicGeometry.Modules.GlobalSections
import all TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! # Multiplication by generators of a Cartier ideal on a rational chart -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Scheme.IdealSheafData

namespace Surfaces.Eff

universe u

private theorem product_expression {R ι : Type*} [CommRing R] [Fintype ι]
    (I J : Ideal R) (x : ι → R) (gen : Ideal.span (Set.range x) = I)
    {a : R} (ha : a ∈ I * J) :
    ∃ b : ι → R, (∀ i, b i ∈ J) ∧ ∑ i, b i * x i = a := by
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro r hr s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (gen.symm ▸ hr)
    refine ⟨fun i ↦ s * c i, fun i ↦ J.mul_mem_right _ hs, ?_⟩
    rw [mul_comm _ s, Finset.mul_sum]
    simp only [mul_assoc]
  rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
  exact ⟨fun i ↦ b i + c i, fun i ↦ J.add_mem (hb i) (hc i), by
    simp only [add_mul, Finset.sum_add_distrib]⟩

namespace CartierMultiplication

variable {X : Scheme.{u}} {ι : Type u} [Fintype ι] (I J : X.IdealSheafData)

noncomputable def val (U : X.Opens) : Γ(I.sheaf, U) →+ Γ(X, U) :=
  I.sheafι.app U |>.hom

noncomputable def mul (x : Γ(X, ⊤)) (hx : x ∈ I.sections ⊤) :
    J.sheaf ⟶ (I * J).sheaf :=
  (I * J).sheafLift (J.sheafι ≫ (unit X).globalSectionsSmul x) fun U a ↦
    mul_mem_sections_mul (I.map_mem_sections U.leTop hx) (J.sheafι_app_mem U a)

@[expose] noncomputable def res (U : X.Opens) (x : Γ(X, ⊤)) : Γ(X, U) :=
  X.presheaf.map U.leTop.op x

theorem mul_val (x : Γ(X, ⊤)) (hx : x ∈ I.sections ⊤) (U : X.Opens) (a : Γ(J.sheaf, U)) :
    val (I * J) U ((mul I J x hx).app U a) = val J U a * res U x := by
  rw [mul_comm (val J U a)]
  change (I * J).sheafι.app U ((mul I J x hx).app U a) = _
  unfold mul
  erw [← ConcreteCategory.comp_apply, ← Hom.comp_app, sheafLift_ι, Hom.comp_app,
    ConcreteCategory.comp_apply, globalSectionsSmul_app]
  rfl

variable (x : ι → Γ(X, ⊤)) (hx : ∀ i, x i ∈ I.sections ⊤)
include hx

omit [Fintype ι] in
theorem commute (i j : ι) :
    mul I J (x j) (hx j) ≫ mul I (I * J) (x i) (hx i) =
    mul I J (x i) (hx i) ≫ mul I (I * J) (x j) (hx j) := by
  ext U a
  apply (I * (I * J)).sheafι_app_injective U
  change val (I * (I * J)) U ((mul I (I * J) (x i) (hx i)).app U
    ((mul I J (x j) (hx j)).app U a)) = val (I * (I * J)) U
      ((mul I (I * J) (x j) (hx j)).app U ((mul I J (x i) (hx i)).app U a))
  simp only [mul_val]
  exact mul_right_comm _ _ _

theorem onto (U : X.affineOpens) (gen : Ideal.span (Set.range (res U.val ∘ x)) = I.ideal U)
    (c : Γ((I * J).sheaf, U.val)) :
    ∃ b : ι → Γ(J.sheaf, U.val), ∑ i, (mul I J (x i) (hx i)).app U.val (b i) = c := by
  have h : val (I * J) U.val c ∈ I.ideal U * J.ideal U := by
    have t := (I * J).sheafι_app_mem U.val c
    rw [sections_eq_ideal] at t
    exact t
  obtain ⟨b, hb, eq⟩ := product_expression _ _ _ gen h
  have mem (i) : b i ∈ J.sections U.val := (J.sections_eq_ideal U).symm ▸ hb i
  refine ⟨fun i ↦ J.sectionMk (b i) (mem i), ?_⟩
  apply (show Function.Injective (val (I * J) U.val) from (I * J).sheafι_app_injective _)
  rw [map_sum, ← eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_val]; rfl

theorem relations [IsIntegral X] (U : X.affineOpens) [Nonempty U.val]
    (pr : (I.ideal U).IsPrincipal) (gen : Ideal.span (Set.range (res U.val ∘ x)) = I.ideal U)
    (b : ι → Γ((I * J).sheaf, U.val))
    (rel : ∑ i, (mul I (I * J) (x i) (hx i)).app U.val (b i) = 0) :
    ∃ a : ι → ι → Γ(J.sheaf, U.val), ∀ i,
      ∑ j, (mul I J (x j) (hx j)).app U.val (a i j - a j i) = b i := by
  have h (i) : val (I * J) U.val (b i) ∈ I.ideal U * J.ideal U := by
    have t := (I * J).sheafι_app_mem U.val (b i)
    rw [sections_eq_ideal] at t
    exact t
  have e := congrArg (val (I * (I * J)) U.val) rel
  simp only [map_sum, mul_val, map_zero] at e
  obtain ⟨a, ha, eq⟩ := cartier_relations _ _ pr _ gen _ h e
  have mem (i j) : a i j ∈ J.sections U.val := (J.sections_eq_ideal U).symm ▸ ha i j
  refine ⟨fun i j ↦ J.sectionMk (a i j) (mem i j), fun i ↦ ?_⟩
  apply (show Function.Injective (val (I * J) U.val) from (I * J).sheafι_app_injective _)
  rw [map_sum, ← eq i]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_val, map_sub]; rfl

/-- Global multiplication is surjective if the generators span on affine
charts and the sheaf of coefficients of the pairwise relations has zero H¹. -/
theorem lift {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [IsIntegral X] [IsLocallyNoetherian X] (eff : I.IsEffectiveCartier)
    (gen : ∀ U : X.affineOpens, Ideal.span (Set.range (res U.val ∘ x)) = I.ideal U)
    (van : Subsingleton (Cohomology J.sheaf 1))
    (cd : ∀ P : X.Modules, P.IsQuasicoherent → Subsingleton (Cohomology P 2))
    (c : Γ(X, ⊤)) (hc : c ∈ (I * (I * J)).sections ⊤) :
    ∃ b : ι → Γ(X, ⊤), (∀ i, b i ∈ (I * J).sections ⊤) ∧ ∑ i, b i * x i = c := by
  let α := {U : X.affineOpens // Nonempty U.val ∧ (I.ideal U).IsPrincipal}
  let V : α → X.Opens := fun t ↦ t.val.val
  have basis : TopologicalSpace.Opens.IsBasis (Set.range V) := by
    refine TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {W y} hy ↦ ?_
    obtain ⟨U, le, mem, a, _, eq⟩ := eff.exists_eq_span_singleton_le W hy
    exact ⟨U.val, ⟨⟨U, ⟨⟨y, mem⟩⟩, a, eq⟩, rfl⟩, mem, le⟩
  let span := fun t : α ↦
    letI : Nonempty t.val.val := t.property.1
    relations I J x hx t.val t.property.2 (gen t.val)
  obtain ⟨b, hb⟩ := pair_lift (k := k) van cd (fun i ↦ mul I J (x i) (hx i))
    (fun i ↦ mul I (I * J) (x i) (hx i)) (commute I J x hx) basis
    (fun t ↦ onto I (I * J) x hx t.val (gen t.val)) span ((I * (I * J)).sectionMk c hc)
  refine ⟨fun i ↦ val (I * J) ⊤ (b i), fun i ↦ (I * J).sheafι_app_mem _ _, ?_⟩
  have e := congrArg (val (I * (I * J)) ⊤) hb
  have top (s : Γ(X, ⊤)) : res ⊤ s = s := by
    unfold res
    rw [show (⊤ : X.Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _, X.presheaf.map_id]
    rfl
  simp only [map_sum, mul_val, top] at e
  exact e

end CartierMultiplication

end Surfaces.Eff
