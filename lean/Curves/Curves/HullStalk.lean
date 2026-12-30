/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TorsionStalk
public import Curves.PullbackStalk
public import Curves.NormalizedModule

/-! # Stalks of the pullback modulo torsion -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

namespace Curves.NormalizedModule

open scoped TensorProduct

section Transport

variable {A P Q : Type u} [CommRing A] [AddCommGroup P] [Module A P] [AddCommGroup Q]
  [Module A Q] (e : P ≃ₗ[A] Q)

theorem map_torsion :
    (Submodule.torsion A P).map e.toLinearMap = Submodule.torsion A Q := by
  have h {L N : Type u} [AddCommGroup L] [Module A L] [AddCommGroup N] [Module A N]
      (f : L ≃ₗ[A] N) (z : L) (hz : z ∈ Submodule.torsion A L) :
      f z ∈ Submodule.torsion A N := by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff z).mp hz
    change a.val • z = 0 at ha
    exact (Submodule.mem_torsion_iff _).mpr ⟨a, (f.map_smul a.val z).symm.trans
      ((congrArg f ha).trans (map_zero _))⟩
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact h e z hz
  · intro z hz
    exact ⟨_, h e.symm z hz, e.apply_symm_apply z⟩

def transport :
    (P ⧸ Submodule.torsion A P) ≃ₗ[A] (Q ⧸ Submodule.torsion A Q) :=
  Submodule.Quotient.equiv _ _ e (map_torsion e)

theorem transport_mk (z : P) :
    transport e (Submodule.Quotient.mk z) = Submodule.Quotient.mk (e z) := rfl

end Transport

open TorsionFreeQuotient
attribute [local instance] Curves.pullAction

variable (k : Type u) [Field k] {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k]
  [∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)] (f : V ⟶ W) [IsAffineHom f]
  (N : W.Modules) [N.IsQuasicoherent] [N.IsFiniteType] (x : V)

abbrev normalizedBundle := bundle k ((Scheme.Modules.pullback f).obj N)

def hullStalk :
    letI := (f.stalkMap x).hom.toAlgebra
    (normalizedBundle k f N).obj.presheaf.stalk x ≃ₗ[V.presheaf.stalk x]
      Hull (W.presheaf.stalk (f x)) (V.presheaf.stalk x) (N.presheaf.stalk (f x)) :=
  let _ := (f.stalkMap x).hom.toAlgebra
  (bundleStalk k _ x).trans (transport (pullStalkEquiv f x N).symm)

theorem hullStalk_image (z : N.presheaf.stalk (f x)) :
    letI := (f.stalkMap x).hom.toAlgebra
    hullStalk k f N x (stalkMap (projection ((Scheme.Modules.pullback f).obj N)) x
      (pullGerm f x N z)) = image (W.presheaf.stalk (f x)) (V.presheaf.stalk x) _ z := by
  let _ := (f.stalkMap x).hom.toAlgebra
  let a := (pullStalkEquiv f x N).symm
  have h : a (pullGerm f x N z) = 1 ⊗ₜ[W.presheaf.stalk (f x)] z :=
    (congrArg a (pullStalkEquiv_apply f x N z).symm).trans (a.apply_symm_apply _)
  exact (congrArg (transport a) (bundleStalk_projection k _ x (pullGerm f x N z))).trans
    ((transport_mk a _).trans (congrArg Submodule.Quotient.mk h))

end Curves.NormalizedModule
