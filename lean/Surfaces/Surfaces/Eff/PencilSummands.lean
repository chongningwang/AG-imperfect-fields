/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilDuality
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! # Dual summands and their twists on the projective line -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory projectiveLine Opposite
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

namespace Pencil

variable {X : Scheme.{u}}

private theorem dual_line (L : InvertibleSheaf X) (N : X.Modules) :
    Nonempty ((ihom L.dual.obj).obj N ≅ N ⊗ L.obj) := by
  have a := L.tensorRightDualEquivalence.toAdjunction
  rw [L.tensorRightDualEquivalence_inverse, L.tensorRightDualEquivalence_functor] at a
  have b := a.ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight L.dual.obj).symm
  exact ⟨(Adjunction.rightAdjointUniq (ihom.adjunction _) b).app N⟩

private theorem dual_sum (S : ShortComplex X.Modules) (s : S.Splitting)
    (L : InvertibleSheaf X) (N : X.Modules) {I : Type u} [Finite I]
    (u : S.X₁ ≅ 𝟙_ X.Modules) (e : S.X₃ ≅ ∐ (fun _ : I ↦ L.dual.obj)) :
    Nonempty ((ihom S.X₂).obj N ≅ N ⊞ (∐ fun _ : I ↦ N ⊗ L.obj)) := by
  let D := MonoidalClosed.internalHom.flip.obj N
  have := preservesBinaryBiproducts_of_preservesBinaryProducts D
  have := Functor.additive_of_preservesBinaryBiproducts D
  let a : D.obj (op S.X₁) ≅ N := D.mapIso u.symm.op ≪≫ MonoidalClosed.unitIsoSelf N
  let F := fun _ : I ↦ L.dual.obj
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ N ⊗ L.obj := HasBiproduct.of_hasCoproduct _
  obtain ⟨d⟩ := dual_line L N
  let b : D.obj (op S.X₃) ≅ ∐ (fun _ : I ↦ N ⊗ L.obj) :=
    D.mapIso (e.symm.op ≪≫ opCoproductIsoProduct F) ≪≫
      PreservesProduct.iso D (fun i ↦ op (F i)) ≪≫ Pi.mapIso (fun _ ↦ d) ≪≫
      (biproduct.isoProduct _).symm ≪≫ biproduct.isoCoproduct _
  exact ⟨(s.op.map D).isoBinaryBiproduct ≪≫ biprod.mapIso b a ≪≫ biprod.braiding _ _⟩

noncomputable abbrev line (K : Type u) [Field K] (m : ℤ) : InvertibleSheaf (projectiveLine K) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) m,
    inferInstance⟩

theorem line_class (K : Type u) [Field K] (m : ℤ) :
    mk (line K m) = mk (twistOne K) ^ m :=
  Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun i : ULift.{u} (Fin 2) ↦ coord K i.down) (fun i ↦ coord_mem K i.down)
    (by simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top K) m

private theorem line_tensor (K : Type u) [Field K] (m n : ℤ) :
    Nonempty ((line K m).obj ⊗ (line K n).obj ≅ (line K (m + n)).obj) := by
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk ((line K m).tensorProduct (line K n)) =
      mk (line K (m + n)) by
    rw [mk_tensorProduct, line_class K m, line_class K n, line_class K (m + n), zpow_add])
  exact ⟨((line K m).tensorProductObjIso (line K n)).symm ≪≫ e⟩

variable {K : Type u} [Field K] {E : Scheme.{u}} (f : E ⟶ projectiveLine K)
    {I : Type u} [Finite I] {W : E.Modules}

theorem dual_summands (s : (ShortComplex.cokernelSequence (unitMap f)).Splitting)
    (e : quotient f ≅ ∐ (fun _ : I ↦ (twistOne K).dual.obj))
    (a : (pushforward f).obj W ≅ (ihom (FiniteDuality.algebraSheaf f)).obj (omega K).obj) :
    Nonempty ((pushforward f).obj W ≅
      (line K (-2)).obj ⊞ (∐ fun _ : I ↦ (line K (-1)).obj)) := by
  obtain ⟨d⟩ := dual_sum _ s (twistOne K) (omega K).obj (Iso.refl _) e
  obtain ⟨b⟩ := line_tensor K (-2) 1
  exact ⟨a ≪≫ d ≪≫ biprod.mapIso (Iso.refl _) (Sigma.mapIso fun _ ↦ b)⟩

theorem layer_summands
    (a : (pushforward f).obj W ≅ (line K (-2)).obj ⊞ (∐ fun _ : I ↦ (line K (-1)).obj))
    (m : ℤ) {M : E.Modules} (e : M ≅ (Scheme.Modules.pullback f).obj (line K m).obj) :
    Nonempty ((pushforward f).obj (M ⊗ W) ≅
      (line K (m - 2)).obj ⊞ (∐ fun _ : I ↦ (line K (m - 1)).obj)) := by
  let P := projectiveLine K
  let T := tensorLeft (line K m).obj
  let V := (InvertibleSheaf.toFiniteLocallyFree P).obj (line K m)
  let F := fun _ : I ↦ (line K (-1)).obj
  have : MonoidalPreadditive P.Modules := TauCeti.SheafOfModules.monoidalPreadditive P.sheaf
  let p : T.obj ((pushforward f).obj W) ≅ (pushforward f).obj (M ⊗ W) :=
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f V).app W ≪≫
      (pushforward f).mapIso (whiskerRightIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f V) ≪≫ e.symm) W)
  obtain ⟨b⟩ := line_tensor K m (-2)
  obtain ⟨c⟩ := line_tensor K m (-1)
  let d : T.obj (∐ F) ≅ ∐ (fun _ : I ↦ (line K (m - 1)).obj) :=
    PreservesCoproduct.iso T F ≪≫ Sigma.mapIso fun _ ↦ c
  have s := ShortComplex.Splitting.ofHasBinaryBiproduct (line K (-2)).obj (∐ F)
  exact ⟨p.symm ≪≫ T.mapIso a ≪≫ (s.map T).isoBinaryBiproduct ≪≫ biprod.mapIso b d⟩

end Pencil


end Surfaces.Eff
