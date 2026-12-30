/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.LayerDescent
public import Curves.ConstantCohomology
public import Curves.ConstantEuler

/-! # Euler characteristics of the contracted layers -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves.GenericFiltration

attribute [local instance] cohomologyBaseModule

open Scheme.IdealSheafData

variable (k : Type u) [Field k] (T : Scheme.{u}) [T.Over (Spec (.of k))]

theorem euler_zero (M : T.Modules) (h : IsZero M) : eulerCharBelow k T M 2 = 0 := by
  have hz (i : ℕ) : Subsingleton (Cohomology M i) := by
    have he := cohomologyMapBaseLinear_id k T M i
    rw [h.eq_of_src (𝟙 M) 0, cohomologyMapBaseLinear_zero] at he
    exact ⟨fun a b ↦ (LinearMap.congr_fun he a).symm.trans (LinearMap.congr_fun he b)⟩
  rw [eulerCharBelow_two, Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  simp

variable [IrreducibleSpace T]

theorem euler_layer (j : ℕ) :
    eulerCharBelow k T (layer T j) 2 =
      eulerCharBelow k T.nilradical.subscheme (reducedLayer T j) 2 :=
  (eulerCharBelow_congr k (layerIso T j) 2).trans
    (T.nilradical.subschemeι.eulerCharBelow_pushforward k _ 2)

variable [IsSeparated (T ↘ Spec (.of k))]
  (cover : ∃ U V : T.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤)
  (fin : ∀ j n, FiniteDimensional k (Cohomology (filtration T j).sheaf n))

include cover fin

theorem euler_step (j : ℕ) :
    eulerCharBelow k T (filtration T j).sheaf 2 =
      eulerCharBelow k T (filtration T (j + 1)).sheaf 2 +
      eulerCharBelow k T.nilradical.subscheme (reducedLayer T j) 2 := by
  rw [← euler_layer]
  exact eulerCharBelow_eq_add k (TauCeti.cokernelSequence_shortExact
    (idealInclusion (filtration_anti T (Nat.le_succ j)))) 2
    (fun i _ _ ↦ fin _ i) (fun i _ ↦ fin _ i)
    (subsingleton_cohomology_of_two_le_of_isSeparated (R := k) cover
      (filtration T (j + 1)).sheaf 2 le_rfl)

theorem euler_partial (n : ℕ) :
    eulerCharBelow k T (𝟙_ T.Modules) 2 =
      eulerCharBelow k T (filtration T n).sheaf 2 +
      ∑ j ∈ Finset.range n, eulerCharBelow k T.nilradical.subscheme (reducedLayer T j) 2 := by
  induction n with
  | zero =>
    rw [filtration_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    exact (eulerCharBelow_congr k (asIso (⊤ : T.IdealSheafData).sheafι) 2).symm
  | succ n ih =>
    rw [ih, euler_step k T cover fin n, Finset.sum_range_succ]
    abel

theorem euler_sum [IsLocallyNoetherian T] (hi : ∀ x, Function.Injective (toGeneric T x)) :
    eulerCharBelow k T (𝟙_ T.Modules) 2 =
      ∑ j ∈ Finset.range (depth T),
        eulerCharBelow k T.nilradical.subscheme (reducedLayer T j) 2 := by
  rw [euler_partial k T cover fin (depth T), filtration_last T hi,
    euler_zero k T _ isZero_sheaf_bot, zero_add]

end Curves.GenericFiltration
