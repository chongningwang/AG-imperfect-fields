/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PlaneReflexive
public import Surfaces.Red.Duality.FiniteProjection
public import TauCeti.CategoryTheory.Monoidal.Closed.Kernels
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-! # Negative twists of internal duals on the projective plane -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass Filter

namespace Surfaces.Eff

universe u

namespace CanonicalExistence

variable {X : Scheme.{u}}

/-- A surjection from a sum of copies of a single inverse power,
with an arbitrarily large exponent. -/
theorem negative_cover [IsNoetherian X] (L : InvertibleSheaf X)
    (gen : ∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
      IsAffineOpen (L.obj.nonvanishingLocus s))
    (M : X.Modules) [M.IsFinitePresentation] (b : ℕ) :
    ∃ n ≥ b, ∃ (I : Type u) (_ : Finite I),
      (∐ fun _ : I ↦ (Ample.power L n).dual.obj).IsFinitePresentation ∧
      ∃ p : (∐ fun _ : I ↦ (Ample.power L n).dual.obj) ⟶ M, Epi p := by
  obtain ⟨n, hn, σ, hs⟩ :=
    ((eventually_ge_atTop b).and
      (eventually_exists_generatingSections_tensor_tensorPow M gen)).exists
  let W := Ample.power L n
  let N := W.dual.obj
  let P : X.Modules := SheafOfModules.free σ.I
  let p : P ⟶ M ⊗ W.obj := σ.π
  have : Epi p := σ.epi
  have : Epi (p ▷ N) := (tensorRight _).map_epi p
  let d : (M ⊗ W.obj) ⊗ N ≅ M :=
    α_ M W.obj N ≪≫ whiskerLeftIso M W.evaluationDualIso ≪≫ ρ_ M
  have : Finite σ.I := hs.finite
  have : HasBiproduct (C := X.Modules) fun _ : σ.I ↦ 𝟙_ X.Modules := HasBiproduct.of_hasCoproduct _
  let e₀ : P ≅ (⨁ fun _ : σ.I ↦ 𝟙_ X.Modules) :=
    (TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) σ.I).symm
  let e₁ := e₀ ≪≫ biproduct.isoCoproduct _
  let e : P ⊗ N ≅ (∐ fun _ : σ.I ↦ N) :=
    whiskerRightIso e₁ N ≪≫ PreservesCoproduct.iso (tensorRight N) _ ≪≫
      Sigma.mapIso fun _ ↦ λ_ N
  have fp : (P ⊗ N).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  exact ⟨n, hn, σ.I, hs.finite,
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e fp,
    e.inv ≫ p ▷ N ≫ d.hom, inferInstance⟩

private theorem kernel_one {A B : X.Modules} (f : A ⟶ B)
    (zero : Subsingleton (Cohomology B 0)) (one : Subsingleton (Cohomology A 1)) :
    Subsingleton (Cohomology (kernel f) 1) := by
  let p := Abelian.factorThruImage f
  let i := Abelian.image.ι f
  let e : kernel f ≅ kernel p :=
    kernelIsoOfEq (Abelian.image.fac f).symm ≪≫ kernelCompMono p i
  have van : Subsingleton (Cohomology (Abelian.image f) 0) :=
    (cohomologyMap_injective i).subsingleton
  exact @Equiv.subsingleton _ _
    ((cohomologyFunctor _ 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv
    (subsingleton_cohomology_X₁ (TauCeti.kernelSequence_shortExact p) 0 1 rfl van one)

variable (k : Type u) [Field k]

private theorem one_copy (L : InvertibleSheaf X) (N : X.Modules) :
    Nonempty ((ihom L.dual.obj).obj N ≅ N ⊗ L.obj) := by
  have a := L.tensorRightDualEquivalence.toAdjunction
  rw [L.tensorRightDualEquivalence_inverse, L.tensorRightDualEquivalence_functor] at a
  have c := a.ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight L.dual.obj).symm
  exact ⟨(Adjunction.rightAdjointUniq (ihom.adjunction _) c).app N⟩

private theorem dual_copies {Q : X.Modules} (L : InvertibleSheaf X) (N : X.Modules)
    (I : Type u) [Finite I] [HasBiproduct (C := X.Modules) (fun _ : I ↦ N ⊗ L.obj)] :
    (Q ≅ ∐ (fun _ : I ↦ L.dual.obj)) →
    Nonempty ((ihom Q).obj N ≅
      ⨁ fun _ : I ↦ N ⊗ L.obj) := by
  intro e
  obtain ⟨d⟩ := one_copy L N
  let F := fun _ : I ↦ L.dual.obj
  let D := internalHom.flip.obj N
  exact ⟨D.mapIso (e.symm.op ≪≫ opCoproductIsoProduct F) ≪≫
    PreservesProduct.iso D (fun i ↦ op (F i)) ≪≫
    Pi.mapIso (fun _ ↦ d) ≪≫ (biproduct.isoProduct _).symm⟩

private theorem sum_negative (m n : ℕ) (lt : m < n) (I : Type u) [Finite I] :
    let L := Ample.power (twist k 1) m
    let N := (twist k (-(n : ℤ))).obj
    let S := (ihom (∐ fun _ : I ↦ L.dual.obj)).obj N
    Subsingleton (Cohomology S 0) ∧ Subsingleton (Cohomology S 1) := by
  intro L N S
  let _ := Fintype.ofFinite I
  let T := twist k (-(n : ℤ))
  let U := twist k (-(n : ℤ) + m)
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk (T.tensorProduct L) = mk U by
    unfold T U L
    rw [mk_tensorProduct, Ample.power_mk, twist_class k (-(n : ℤ)),
      twist_class k (-(n : ℤ) + m), zpow_add, zpow_natCast])
  let v : N ⊗ L.obj ≅ U.obj := (T.tensorProductObjIso L).symm ≪≫ e
  have : HasBiproduct (C := (plane k).Modules) fun _ : I ↦ N ⊗ L.obj :=
    HasBiproduct.of_hasCoproduct _
  have : HasBiproduct (C := (plane k).Modules) fun _ : I ↦ U.obj :=
    HasBiproduct.of_hasCoproduct _
  obtain ⟨d⟩ := dual_copies L N I (Iso.refl _)
  let r : S ≅ ⨁ fun _ : I ↦ U.obj := d ≪≫ biproduct.mapIso (fun _ ↦ v)
  have transfer (j : ℕ) (h : Subsingleton (Cohomology U.obj j)) :
      Subsingleton (Cohomology S j) :=
    ((cohomologyBaseLinearEquivOfIso k r j).trans
      (cohomologyBiproductLinearEquiv k (fun _ : I ↦ U.obj) j)).toEquiv.subsingleton
  let b := Pi.basisFun k Index.{u}
  exact ⟨transfer 0 (TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
    (show -(n : ℤ) + m < 0 by omega) b),
    transfer 1 (b.subsingleton_cohomology_twistingSheaf_of_lt_card _ one_pos
      (by simp [Index]))⟩

theorem negative_ihom (M : (plane k).Modules) [M.IsFinitePresentation] :
    ∀ᶠ n : ℕ in atTop,
      Subsingleton (Cohomology ((ihom M).obj (twist k (-(n : ℤ))).obj) 1) := by
  have := plane_proper k
  have := isNoetherian_of_finiteType (plane k ↘ Spec (.of k))
  obtain ⟨a, _, I, finI, fp, p, epi⟩ := negative_cover _ (plane_generators k) M 0
  have := isFinitePresentation_kernel p
  obtain ⟨b, _, J, finJ, fq, q, eq⟩ := negative_cover _ (plane_generators k) (kernel p) 0
  filter_upwards [eventually_gt_atTop a, eventually_gt_atTop b] with n ha hb
  let N := (twist k (-(n : ℤ))).obj
  let e := TauCeti.ihomIsoKernelOfIsColimit (kernel.ι p) p (kernel.condition p)
    (TauCeti.kernelSequence_shortExact p).gIsCokernel N
  have zero := (sum_negative k b n hb J).1
  have van : Subsingleton (Cohomology ((ihom (kernel p)).obj N) 0) :=
    (cohomologyMap_injective ((pre q).app N)).subsingleton
  exact @Equiv.subsingleton _ _
    ((cohomologyFunctor _ 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv
    (kernel_one _ van (sum_negative k a n ha I).2)

/-- The dual of a vector bundle gives the required negative first-cohomology bound. -/
theorem negative_bundle (B : FiniteLocallyFreeSheaf (plane k)) :
    ∀ᶠ n : ℕ in atTop,
      Subsingleton (Cohomology (B.obj ⊗ (twist k (-(n : ℤ))).obj) 1) := by
  let M := FiniteLocallyFreeSheaf.dual B
  have : M.obj.IsLocallyFree := M.property.1
  have : M.obj.IsFinitePresentation := M.property.2
  have : IsIso (TauCeti.dualTensorIhom (C := (plane k).Modules) M.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree M.obj
  let d : B.obj ≅ (ihom M.obj).obj (𝟙_ (plane k).Modules) :=
    (Scheme.Modules.isFiniteLocallyFree (plane k)).ι.mapIso (FiniteLocallyFreeSheaf.evalIso B)
  filter_upwards [negative_ihom k M.obj] with n van
  let N := (twist k (-(n : ℤ))).obj
  let e : B.obj ⊗ N ≅ (ihom M.obj).obj N :=
    whiskerRightIso d N ≪≫ (asIso (TauCeti.dualTensorIhom (C := (plane k).Modules) M.obj)).app N
  exact @Equiv.subsingleton _ _
    ((cohomologyFunctor _ 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv van

variable {k} {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]

theorem negative_projection (dim : topologicalKrullDim Y = 2)
    (f : Y ⟶ plane k) [IsFinite f] :
    let L := (InvertibleSheaf.pullback f).obj (twist k 1)
    ∀ᶠ n : ℕ in atTop, Subsingleton (Cohomology (Ample.power L n).dual.obj 1) := by
  intro L
  have := plane_proper k
  have := isNoetherian_of_finiteType (plane k ↘ Spec (.of k))
  have := projection_flat dim f
  let B : FiniteLocallyFreeSheaf (plane k) :=
    ⟨FiniteDuality.algebraSheaf f, isFiniteLocallyFree_pushforward_unit f⟩
  filter_upwards [negative_bundle k B] with n van
  let N := twist k (-(n : ℤ))
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk (Ample.power L n).dual =
      mk ((InvertibleSheaf.pullback f).obj N) by
    unfold N L
    rw [← inv_mk, Ample.power_mk, ← pullback_mk, ← pullback_mk, twist_class k (-(n : ℤ)),
      zpow_neg, zpow_natCast, pullback_inv, pullback_pow])
  let d : B.obj ⊗ N.obj ≅ (pushforward f).obj (Ample.power L n).dual.obj :=
    asIso (FiniteDuality.projection f N.obj) ≪≫ (pushforward f).mapIso e.symm
  let r := (cohomologyFunctor _ 1).mapIso d ≪≫
    f.cohomologyPushforwardIsoOfIsAffineHom (Ample.power L n).dual.obj 1
  exact @Equiv.subsingleton _ _ r.symm.addCommGroupIsoToAddEquiv.toEquiv van

end CanonicalExistence

end Surfaces.Eff
