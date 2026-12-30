/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.HullRank

/-! # Comparison of normalization with extension of scalars modulo torsion -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

namespace Curves.NormalizedModule

open scoped TensorProduct

section Algebra

variable (R B M : Type u) [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup M] [Module R M]

def imageLinear : M →ₗ[R] Hull R B M :=
  ((Submodule.torsion B (B ⊗[R] M)).mkQ.restrictScalars R).comp (TensorProduct.mk R B M 1)

theorem imageLinear_apply (z : M) : imageLinear R B M z = image R B M z := rfl

abbrev defectModule := Hull R B M ⧸ LinearMap.range (imageLinear R B M)

end Algebra

open TorsionFreeQuotient Modification

variable (k : Type u) [Field k] {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k]
  [∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)] (f : V ⟶ W) [IsAffineHom f]
  (N : W.Modules) [N.IsQuasicoherent] [N.IsFiniteType] (x : V)

abbrev directBundle := (pushforward f).obj (normalizedBundle k f N).obj

def normalize : N ⟶ directBundle k f N :=
  pullSection f N ≫ (pushforward f).map (projection ((Scheme.Modules.pullback f).obj N))

omit [IsAffineHom f] in
theorem normalize_apply (z : N.presheaf.stalk (f x)) :
    moduleGerm f x (normalizedBundle k f N).obj (stalkMap (normalize k f N) (f x) z) =
      stalkMap (projection ((Scheme.Modules.pullback f).obj N)) x (pullGerm f x N z) := by
  obtain ⟨U, hu, s, rfl⟩ := N.presheaf.exists_germ_eq z
  erw [stalkMap_germ, pullGerm_germ, stalkMap_germ, moduleGerm_germ, f.pullbackSections_apply]
  rfl

theorem normalize_image (z : N.presheaf.stalk (f x)) :
    letI := (f.stalkMap x).hom.toAlgebra
    hullStalk k f N x (moduleGerm f x (normalizedBundle k f N).obj
      (stalkMap (normalize k f N) (f x) z)) =
        imageLinear (W.presheaf.stalk (f x)) (V.presheaf.stalk x) _ z := by
  let _ := (f.stalkMap x).hom.toAlgebra
  exact (congrArg (hullStalk k f N x) (normalize_apply k f N x z)).trans
    (hullStalk_image k f N x z)

variable [UniversallyClosed f] (hx : ∀ y, f y = f x → y = x)

def directHull :
    letI := (f.stalkMap x).hom.toAlgebra
    (directBundle k f N).presheaf.stalk (f x) ≃ₗ[W.presheaf.stalk (f x)]
      Hull (W.presheaf.stalk (f x)) (V.presheaf.stalk x) (N.presheaf.stalk (f x)) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  let M := (normalizedBundle k f N).obj
  let _ := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
  have : IsScalarTower (W.presheaf.stalk (f x)) (V.presheaf.stalk x) (M.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact (directStalk f x M hx).trans
    ((hullStalk k f N x).restrictScalars (W.presheaf.stalk (f x)))

theorem directHull_comp :
    letI := (f.stalkMap x).hom.toAlgebra
    (directHull k f N x hx).toLinearMap.comp (stalkMap (normalize k f N) (f x)) =
      imageLinear (W.presheaf.stalk (f x)) (V.presheaf.stalk x) (N.presheaf.stalk (f x)) :=
  let _ := (f.stalkMap x).hom.toAlgebra
  LinearMap.ext (normalize_image k f N x)

def defectEquiv :
    letI := (f.stalkMap x).hom.toAlgebra
    (cokernel (normalize k f N) : W.Modules).presheaf.stalk (f x) ≃ₗ[W.presheaf.stalk (f x)]
      defectModule (W.presheaf.stalk (f x)) (V.presheaf.stalk x) (N.presheaf.stalk (f x)) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have : (directBundle k f N).IsQuasicoherent :=
    isQuasicoherent_pushforward (normalizedBundle k f N).obj f
  refine (cokernelStalkEquiv _ _).trans (Submodule.Quotient.equiv _ _ (directHull k f N x hx) ?_)
  rw [← LinearMap.range_comp, directHull_comp]

end Curves.NormalizedModule
