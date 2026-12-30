/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DivisorNeighborhood
public import Surfaces.Eff.CartierLayer
import all Surfaces.Eff.FiberLifting

/-! # Successive kernels of restriction to a Cartier divisor -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory Surfaces.Red

namespace Surfaces.Eff

universe u

namespace CartierResidue

variable {X Z : Scheme.{u}} (I : X.IdealSheafData) (cart : I.IsEffectiveCartier)

include cart in
theorem regular_tensor (M : X.Modules) (mon : Mono ((action I).app M)) :
    Mono ((action I).app (I.sheaf ⊗ M)) := by
  have := tensor_equivalence I cart
  rw [action_tensor]
  exact (tensorLeft I.sheaf).map_mono ((action I).app M)

theorem regular_iso {A B : X.Modules} (r : A ≅ B) (mon : Mono ((action I).app B)) :
    Mono ((action I).app A) := by
  have h := (action I).naturality r.hom
  have : Mono ((tensorLeft I.sheaf).map r.hom ≫ (action I).app B) := by infer_instance
  exact mono_of_mono_fac h.symm

include cart in
theorem order_power [IsNoetherian X] (e : Z ≅ I.subscheme) (i : Z ⟶ X)
    (fac : e.hom ≫ I.subschemeι = i) [IsClosedImmersion i]
    (M : X.Modules) [M.IsFinitePresentation] (reg : Mono ((action I).app M)) (n : ℕ) :
    Nonempty (vanishingOrder i M n ≅ (I ^ n).sheaf ⊗ M) ∧
    Mono ((action I).app (vanishingOrder i M n)) := by
  induction n with
  | zero =>
    rw [vanishingOrder, pow_zero, Scheme.IdealSheafData.one_eq_top]
    let t : (⊤ : X.IdealSheafData).sheaf ≅ 𝟙_ X.Modules :=
      asIso (⊤ : X.IdealSheafData).sheafι
    exact ⟨⟨(λ_ M).symm ≪≫ whiskerRightIso t.symm M⟩, reg⟩
  | succ n ih =>
    obtain ⟨⟨b⟩, mon⟩ := ih
    let A := vanishingOrder i M n
    have := vanishingOrder_fp i M n
    have ex : (ShortComplex.mk _ _ (action_zero I A)).ShortExact :=
      .mk' (action_exact I A) mon (closed_restriction_epi _ _)
    obtain ⟨z, h⟩ := compare_sequence e _ i fac _ _ ex
    let r : vanishingOrder i M (n + 1) ≅ I.sheaf ⊗ A := by
      rw [vanishingOrder]
      exact (Limits.kernelIsKernel _).conePointUniqueUpToIso h.fIsKernel
    have := iso_sheafMul (I ^ n) cart
    refine ⟨⟨r ≪≫ whiskerLeftIso I.sheaf b ≪≫ (α_ _ _ _).symm ≪≫ ?_⟩,
      regular_iso I r (regular_tensor I cart A mon)⟩
    rw [pow_succ]
    exact whiskerRightIso ((β_ _ _) ≪≫ asIso ((I ^ n).sheafMul I)) M

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [IsNoetherian X]
    {N : X.Modules} [N.IsFinitePresentation]

theorem regular_dualizing (can : DualizingAt k X 2 N)
    (two : ∀ A : I.subscheme.Modules, A.IsQuasicoherent → Subsingleton (Cohomology A 2))
    (d : I.IsEffectiveCartier) : Mono ((action I).app N) := by
  let G := tensorRight d.toInvertibleSheaf.dual.obj
  let adj := twistAdj I d
  have : (G.obj N).IsFinitePresentation :=
    @TauCeti.SheafOfModules.isFinitePresentation_tensorObj _ _ _ _ X.sheaf _ _
      ‹N.IsFinitePresentation› (InvertibleSheaf.isFinitePresentation_obj _)
  have := tensor_equivalence I d
  have := inclusion_mono I adj can two
  have h : (action I).app N =
      (tensorLeft I.sheaf).map (inclusion I adj N) ≫ adj.counit.app N :=
    ((adj.homEquiv N N).symm_apply_apply ((action I).app N)).symm.trans
      (adj.homEquiv_counit _ _ (inclusion I adj N))
  rw [h]
  infer_instance

theorem order_adjoint (d : I.IsEffectiveCartier) (can : DualizingAt k X 2 N)
    (two : ∀ A : I.subscheme.Modules, A.IsQuasicoherent → Subsingleton (Cohomology A 2))
    (e : Z ≅ I.subscheme) (i : Z ⟶ X) (fac : e.hom ≫ I.subschemeι = i)
    [IsClosedImmersion i] (n : ℕ) :
    Nonempty ((pullback i).obj (vanishingOrder i N n) ≅
      (pullback i).obj (I ^ (n + 1)).sheaf ⊗
      (pullback i).obj (N ⊗ d.toInvertibleSheaf.dual.obj)) := by
  have := tensor_equivalence I d
  have := iso_sheafMul (I ^ n) d
  let T := N ⊗ d.toInvertibleSheaf.dual.obj
  let a : I.sheaf ⊗ T ≅ N := asIso ((twistAdj I d).counit.app N)
  obtain ⟨⟨b⟩, _⟩ := order_power I d e i fac N (regular_dualizing I can two d) n
  rw [pow_succ]
  let r := b ≪≫ whiskerLeftIso (I ^ n).sheaf a.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (asIso ((I ^ n).sheafMul I)) T
  exact ⟨(pullback i).mapIso r ≪≫
    asIso (Functor.OplaxMonoidal.δ (pullback i) (I ^ n * I).sheaf T)⟩

end CartierResidue

end Surfaces.Eff
