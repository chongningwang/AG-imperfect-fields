/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilSummands
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! # Higher cohomology of positive adjoint layers on a finite pencil -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

namespace Pencil

variable {K : Type u} [Field K] {E : Scheme.{u}} (f : E ⟶ projectiveLine K)

private theorem sum_one {I : Type u} [Finite I] (m : ℤ) (pos : 1 ≤ m) :
    Subsingleton (Cohomology ((line K (m - 2)).obj ⊞ (∐ fun _ : I ↦ (line K (m - 1)).obj)) 1) := by
  let _ := Fintype.ofFinite I
  have vanish (n : ℤ) (hn : -1 ≤ n) : Subsingleton (Cohomology (line K n).obj 1) :=
    (Pi.basisFun K (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := n) (by simp; omega) one_pos
  let F := fun _ : I ↦ (line K (m - 1)).obj
  have : HasBiproduct F := HasBiproduct.of_hasCoproduct _
  have := vanish (m - 1) (by omega)
  have vs : Subsingleton (Cohomology (∐ F) 1) :=
    ((cohomologyBaseLinearEquivOfIso K (biproduct.isoCoproduct F).symm 1).trans
      (cohomologyBiproductLinearEquiv K F 1)).toEquiv.subsingleton
  exact subsingleton_cohomology_X₂
    (ShortComplex.Splitting.ofHasBinaryBiproduct (line K (m - 2)).obj (∐ F)).shortExact
    1 (vanish _ (by omega)) vs

theorem pullback_power {X : Scheme.{u}} (J : X.IdealSheafData) (d : J.IsEffectiveCartier)
    (i : E ⟶ X)
    (e : ((InvertibleSheaf.pullback i).obj d.toInvertibleSheaf).obj ≅
      (Scheme.Modules.pullback f).obj (twistOne K).obj) (m : ℕ) :
    Nonempty ((Scheme.Modules.pullback i).obj (J ^ m).sheaf ≅
      (Scheme.Modules.pullback f).obj (line K m).obj) := by
  let D := (TauCeti.isEffectiveCartier_pow d m).toInvertibleSheaf
  have a : mk ((InvertibleSheaf.pullback i).obj d.toInvertibleSheaf) =
      mk ((InvertibleSheaf.pullback f).obj (twistOne K)) := mk_eq_mk_iff.mpr ⟨e⟩
  have h : mk ((InvertibleSheaf.pullback i).obj D) =
      mk ((InvertibleSheaf.pullback f).obj (line K m)) := by
    unfold D
    rw [← pullback_mk, mk_toInvertibleSheaf_pow d m, pullback_pow, pullback_mk, a,
      ← pullback_mk f (line K m), line_class, zpow_natCast, pullback_pow, pullback_mk]
  rw [← (TauCeti.isEffectiveCartier_pow d m).toInvertibleSheaf_obj]
  exact mk_eq_mk_iff.mp h

variable [IsFinite f] {I : Type u} [Finite I] {W : E.Modules}

theorem layer_vanishing
    (a : (pushforward f).obj W ≅ (line K (-2)).obj ⊞ (∐ fun _ : I ↦ (line K (-1)).obj))
    (m : ℤ) (pos : 1 ≤ m) {M A : E.Modules} [A.IsQuasicoherent]
    (e : M ≅ (Scheme.Modules.pullback f).obj (line K m).obj)
    (r : A ≅ M ⊗ W) : Subsingleton (Cohomology A 1) := by
  obtain ⟨d⟩ := layer_summands f a m e
  let b := f.cohomologyPushforwardIsoOfIsAffineHom A 1
  let c := b.symm ≪≫ (cohomologyFunctor _ 1).mapIso ((pushforward f).mapIso r ≪≫ d)
  exact @Equiv.subsingleton _ _ c.addCommGroupIsoToAddEquiv.toEquiv
    (sum_one (K := K) (I := I) m pos)


private theorem rank_left (A B : (projectiveLine K).Modules)
    (v : Subsingleton (Cohomology B 1)) :
    Module.finrank K (Cohomology (A ⊞ B) 1) = Module.finrank K (Cohomology A 1) := by
  let P := projectiveLine K
  let a := cohomologyMapBaseLinear K P (biprod.fst : A ⊞ B ⟶ A) 1
  let b := cohomologyMapBaseLinear K P (biprod.inl : A ⟶ A ⊞ B) 1
  have left : Function.LeftInverse b a := by
    intro x
    have h := congrArg (fun g : A ⊞ B ⟶ A ⊞ B ↦ cohomologyMapBaseLinear K P g 1)
      (biprod.total (X := A) (Y := B))
    simp only [cohomologyMapBaseLinear_add, cohomologyMapBaseLinear_comp,
      cohomologyMapBaseLinear_id] at h
    have eq := DFunLike.congr_fun h x
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      v.elim (cohomologyMapBaseLinear K P (biprod.snd : A ⊞ B ⟶ B) 1 x) 0,
      map_zero, add_zero] at eq
    exact eq
  have right : Function.RightInverse b a := by
    intro x
    unfold a b
    rw [← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp, biprod.inl_fst,
      cohomologyMapBaseLinear_id]
    rfl
  exact (LinearEquiv.ofBijective a ⟨left.injective, right.surjective⟩).finrank_eq

theorem dual_rank [E.Over (Spec (.of K))] [f.IsOver (Spec (.of K))] [W.IsQuasicoherent]
    (a : (pushforward f).obj W ≅ (line K (-2)).obj ⊞ (∐ fun _ : I ↦ (line K (-1)).obj)) :
    Module.finrank K (Cohomology W 1) = 1 := by
  let _ := Fintype.ofFinite I
  let F := fun _ : I ↦ (line K (-1)).obj
  have : HasBiproduct F := HasBiproduct.of_hasCoproduct _
  have : Subsingleton (Cohomology (line K (-1)).obj 1) :=
    (Pi.basisFun K (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := -1) (by norm_num) one_pos
  have v : Subsingleton (Cohomology (∐ F) 1) :=
    ((cohomologyBaseLinearEquivOfIso K (biproduct.isoCoproduct F).symm 1).trans
      (cohomologyBiproductLinearEquiv K F 1)).toEquiv.subsingleton
  rw [← (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K W 1).finrank_eq,
    (cohomologyBaseLinearEquivOfIso K a 1).finrank_eq, rank_left _ _ v]
  have := finiteDimensional_cohomology_of_isCurveOver K (omega K).obj 1
  exact ((line_dualizing K).ranks (omega K) (InvertibleSheaf.trivial _)
    (by rw [mk_trivial, mul_one])).trans (projectiveLine.finrank_cohomology_zero_trivial K)

end Pencil

end Surfaces.Eff
