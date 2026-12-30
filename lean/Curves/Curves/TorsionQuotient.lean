/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GenericRestriction
public import TauCeti.AlgebraicGeometry.Modules.FiniteType

/-! # The quotient by torsion on an integral scheme -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

namespace Curves.TorsionFreeQuotient

variable {X : Scheme.{u}} [IsIntegral X] (M : X.Modules)

abbrev quotient := image (restriction M)

abbrev projection : M ⟶ quotient M := factorThruImage (restriction M)

variable [M.IsQuasicoherent]

theorem quotient_quasicoherent : (quotient M).IsQuasicoherent := by
  have := target_quasicoherent M
  exact isQuasicoherent_image _

attribute [local instance] quotient_quasicoherent

theorem projection_surjective {U : X.Opens} (hu : IsAffineOpen U) :
    Function.Surjective ((projection M).app U) :=
  (projection M).app_surjective_of_epi_of_isAffineOpen U hu

theorem projection_zero_iff {U : X.Opens} [Nonempty U] (hu : IsAffineOpen U) (s : Γ(M, U)) :
    (projection M).app U s = 0 ↔ ∃ a : Γ(X, U), a ≠ 0 ∧ a • s = 0 := by
  rw [← restriction_zero_iff M hu]
  let i := image.ι (restriction M)
  have he : i.app U ((projection M).app U s) = (restriction M).app U s :=
    congrArg (fun f ↦ Hom.app f U s) (image.fac (restriction M))
  rw [← he, (map_eq_zero_iff _ (app_injective_of_mono i U))]

theorem sections_regular {U : X.Opens} [Nonempty U] (hu : IsAffineOpen U)
    (a : Γ(X, U)) (ha : a ≠ 0) (z : Γ(quotient M, U)) (hz : a • z = 0) : z = 0 := by
  obtain ⟨s, rfl⟩ := projection_surjective M hu z
  let f : Γ(M, U) →ₗ[Γ(X, U)] Γ(quotient M, U) := ((projection M).val.app (.op U)).hom
  have h : (projection M).app U (a • s) = 0 := (f.map_smul a s).trans hz
  obtain ⟨b, hb, he⟩ := (projection_zero_iff M hu _).mp h
  exact (projection_zero_iff M hu s).mpr ⟨b * a, mul_ne_zero hb ha, (mul_smul _ _ _).trans he⟩

theorem sections_torsionFree {U : X.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    Module.IsTorsionFree Γ(X, U) Γ(quotient M, U) := by
  constructor
  intro a ha z w h
  change a • z = a • w at h
  exact sub_eq_zero.mp (sections_regular M hu a ha.ne_zero (z - w) (by rw [smul_sub, h, sub_self]))

end Curves.TorsionFreeQuotient
