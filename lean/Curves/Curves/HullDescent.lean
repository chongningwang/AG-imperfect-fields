/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.HullLift

/-! # Torsion-free pullbacks along a quotient of the source -/

@[expose] public section
noncomputable section

open Module
open scoped TensorProduct
universe u

namespace Curves.NormalizedModule

variable {R A C M N : Type u} [CommRing R] [CommRing A] [CommRing C]
  [Algebra R A] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [IsDomain C]
  (h : Function.Surjective (algebraMap R A)) (e : M ≃ₗ[R] N)

variable (C) in
def descend : Hull R C N →ₗ[C] Hull A C M :=
  lift (((imageLinear A C M).restrictScalars R).comp e.symm.toLinearMap)

theorem descend_image (m : M) :
    descend C e (image R C N (e m)) = image A C M m := by
  unfold descend
  rw [lift_image]
  simp [imageLinear_apply]

variable (C) in
def ascend : Hull A C M →ₗ[C] Hull R C N :=
  lift (((imageLinear R C N).comp e.toLinearMap).extendScalarsOfSurjective h)

theorem ascend_image (m : M) :
    ascend C h e (image A C M m) = image R C N (e m) := by
  unfold ascend
  rw [lift_image]
  rfl

variable (C) in
def descendEquiv : Hull R C N ≃ₗ[C] Hull A C M := by
  have hl : (ascend C h e).comp (descend C e) = LinearMap.id := by
    apply hull_ext
    intro n
    obtain ⟨m, rfl⟩ := e.surjective n
    rw [LinearMap.comp_apply, descend_image, ascend_image]
    rfl
  have hr : (descend C e).comp (ascend C h e) = LinearMap.id := by
    apply hull_ext
    intro m
    rw [LinearMap.comp_apply, ascend_image, descend_image]
    rfl
  exact LinearEquiv.ofLinearMap _ _ hr hl

include h

theorem descendEquiv_image (m : M) :
    descendEquiv C h e (image R C N (e m)) = image A C M m :=
  descend_image e m

theorem descend_range :
    (descendEquiv C h e) '' Set.range (image R C N) = Set.range (image A C M) := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    obtain ⟨m, rfl⟩ := e.surjective n
    exact ⟨m, (descendEquiv_image h e m).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_, ⟨e m, rfl⟩, descendEquiv_image h e m⟩

variable {k : Type u} [Field k] [Algebra k C] (U : Subalgebra k C)

theorem descend_span :
    Submodule.map ((descendEquiv C h e).restrictScalars U).toLinearMap
      (Submodule.span U (Set.range (image R C N))) =
        Submodule.span U (Set.range (image A C M)) := by
  rw [Submodule.map_span]
  exact congrArg (Submodule.span U) (descend_range h e)

theorem descend_sourceSpan :
    Submodule.map ((descendEquiv C h e).restrictScalars k).toLinearMap (sourceSpan U) =
      sourceSpan U :=
  congrArg (Submodule.restrictScalars k) (descend_span h e U)

def descendQuotient : (Hull R C N ⧸ sourceSpan U) ≃ₗ[k] Hull A C M ⧸ sourceSpan U :=
  Submodule.Quotient.equiv _ _ ((descendEquiv C h e).restrictScalars k)
    (descend_sourceSpan h e U)

end Curves.NormalizedModule
