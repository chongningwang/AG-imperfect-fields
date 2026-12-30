/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.SheafFiltration
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.FiniteType

/-! # Coherent quotients of ideal sheaves -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

open Scheme.IdealSheafData

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules

variable {T : Scheme.{u}} {I J : T.IdealSheafData} (h : I ≤ J)

def idealInclusion : I.sheaf ⟶ J.sheaf :=
  J.sheafLift I.sheafι fun U s ↦ sections_mono h U (I.sheafι_app_mem U s)

theorem idealInclusion_ι : idealInclusion h ≫ J.sheafι = I.sheafι :=
  J.sheafLift_ι _ _

instance : Mono (idealInclusion h) :=
  mono_of_mono_fac (idealInclusion_ι h)

theorem ideal_finite [IsLocallyNoetherian T] (I : T.IdealSheafData) :
    I.sheaf.IsFiniteType := by
  refine (isFiniteType_iff_finite_sections _).mpr fun U hu ↦ ?_
  have : IsNoetherianRing Γ(T, U) := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  let f : Γ(I.sheaf, U) →ₗ[Γ(T, U)] Γ(T, U) :=
    (I.sheafι.val.app (.op U)).hom
  exact Module.Finite.of_injective f (I.sheafι_app_injective U)

abbrev idealQuotient := cokernel (idealInclusion h)

theorem quotient_coherent [IsLocallyNoetherian T] :
    (idealQuotient h).IsQuasicoherent ∧ (idealQuotient h).IsFiniteType := by
  have := ideal_finite I
  have := ideal_finite J
  exact ⟨inferInstance, inferInstance⟩

variable (T : Scheme.{u}) [IrreducibleSpace T]

abbrev layer (j : ℕ) := idealQuotient (filtration_anti T (Nat.le_succ j))

theorem layer_coherent [IsLocallyNoetherian T] (j : ℕ) :
    (layer T j).IsQuasicoherent ∧ (layer T j).IsFiniteType :=
  quotient_coherent _

end Curves.GenericFiltration
