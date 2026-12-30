/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.HullChange
public import Curves.CompletionScalar
public import Curves.CokernelChange

/-! # The local normalization defect after completion -/

@[expose] public section
noncomputable section

open Module IsLocalRing AdicCompletion
universe u

namespace Curves.NormalizedModule

open Curves.Modification

variable (k A B M : Type u) [Field k] [CommRing A] [CommRing B] [IsLocalRing A]
  [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [AddCommGroup M] [Module A M] [Algebra k A] [Algebra k B] [IsScalarTower k A B]

local notation "D" => AdicCompletion (maximalIdeal A) A
local notation "C" => AdicCompletion (maximalIdeal B) B

local instance : Algebra D C := (completedMap A B).toAlgebra
local instance : IsScalarTower A D C :=
  IsScalarTower.of_algebraMap_eq fun a ↦ ((completedMap A B).commutes a).symm
local instance : IsScalarTower k D C :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    (((completedMap A B).restrictScalars k).commutes a).symm

theorem span_completed (s : Set (Hull A C M)) :
    (Submodule.span D s).restrictScalars k =
    (Submodule.span (completedImage A B k) s).restrictScalars k := by
  ext x
  change x ∈ Submodule.span D s ↔ x ∈ Submodule.span (completedImage A B k) s
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ h => exact Submodule.subset_span h
    | zero => exact zero_mem _
    | add _ _ _ _ h g => exact add_mem h g
    | smul a x _ h =>
      exact Submodule.smul_mem _ (⟨completedMap A B a, a, rfl⟩ : completedImage A B k) h
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ h => exact Submodule.subset_span h
    | zero => exact zero_mem _
    | add _ _ _ _ h g => exact add_mem h g
    | smul a x _ h =>
      obtain ⟨a, b, rfl⟩ := a
      exact Submodule.smul_mem _ b h

local instance : FaithfulSMul B C :=
  (faithfulSMul_iff_algebraMap_injective B C).mpr (of_injective (maximalIdeal B) B)

def completedTransition := (transition A B C M).restrictScalars A

theorem extendedRange_eq :
    (extendedRange D (imageLinear A B M) (completedTransition A B M)).restrictScalars k =
      sourceSpan (R := A) (M := M) (completedImage A B k) := by
  unfold extendedRange
  rw [span_completed]
  have h : ⇑((completedTransition A B M).comp (imageLinear A B M)) = image A C M :=
    funext (transition_image A B C M)
  rw [h]
  rfl

variable [Module.Finite A B] [IsNoetherianRing A] [Module.Finite A M]

theorem completedTransition_baseChange : IsBaseChange D (completedTransition A B M) := by
  have := completed_pushout A B
  have := free A B M
  exact restrict_baseChange (transition A B C M) (transition_baseChange A B C M)

set_option maxHeartbeats 800000 in
-- Restricting both quotients to k compares scalar actions through two completion towers.
def defectCompletionEquiv [Module.Finite k (defectModule A B M)] :
    defectModule A B M ≃ₗ[k] Hull A C M ⧸ sourceSpan (completedImage A B k) := by
  have := finite A B M
  have : Module.Finite A (Hull A B M) := Module.Finite.trans B _
  have : IsArtinian A (defectModule A B M) := isArtinian_of_tower k inferInstance
  let e := completedCokernel (imageLinear A B M) (completedTransition A B M)
    (completedTransition_baseChange A B M)
  exact (e.restrictScalars k).trans
    (Submodule.quotEquivOfEq _ _ (extendedRange_eq k A B M))

end Curves.NormalizedModule
