/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.CokernelEuler
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite

/-! # Euler differences for finite direct images on singular curves -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves

attribute [local instance] cohomologyBaseModule

attribute [local instance] stalkModule

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)]
  [W.Over (Spec (.of k))]
  (f : V ⟶ W) [IsFinite f] [f.IsOver (Spec (.of k))] (M : V.Modules)
  [M.IsQuasicoherent] [M.IsFiniteType]

theorem direct_cohomology (n : ℕ) :
    FiniteDimensional k (Cohomology ((pushforward f).obj M) n) := by
  have (x : CodimensionOnePoint V) : IsDiscreteValuationRing (V.presheaf.stalk x.val) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk x
  have := finiteDimensional_cohomology_of_isCurveOver k M n
  exact Module.Finite.equiv (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k M n).symm

include k in
omit [M.IsFiniteType] in
theorem direct_vanish :
    Subsingleton (Cohomology ((pushforward f).obj M) 2) := by
  have (x : CodimensionOnePoint V) : IsDiscreteValuationRing (V.presheaf.stalk x.val) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk x
  have := subsingleton_cohomology_of_two_le_of_isCurveOver k M 2 le_rfl
  exact (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k M 2).injective.subsingleton

theorem direct_euler [W.IsCurveOver k] {N : W.Modules} [N.IsQuasicoherent]
    (φ : N ⟶ (pushforward f).obj M) [Mono φ]
    (h : Subsingleton ((cokernel φ : W.Modules).presheaf.stalk (genericPoint W))) :
    eulerCharBelow k V M 2 - eulerCharBelow k W N 2 =
      ∑ᶠ x : closedPoints W,
        (Module.finrank k ((cokernel φ : W.Modules).presheaf.stalk x.val) : ℤ) := by
  have : ((pushforward f).obj M).IsFiniteType :=
    isFiniteType_of_finite_sections _ (M.finite_sections_pushforward f)
  rw [← eulerCharBelow_pushforward_of_isAffineHom k f M]
  exact euler_sub_eq_colength k φ h (direct_cohomology k f M) (direct_vanish k f M)

end Curves
