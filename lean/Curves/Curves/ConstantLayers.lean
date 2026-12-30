/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.FiltrationEuler

/-! # Euler characteristic of a curve via layers after extension of constants -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves.ConstantExtension

attribute [local instance] cohomologyBaseModule

open GenericFiltration
attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K] (X : Scheme.{u})
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))

theorem finite_ideal_cohomology (I : (base k K X).IdealSheafData) (n : ℕ) :
    FiniteDimensional K (Cohomology I.sheaf n) := by
  have := proper k K X
  have : IsLocallyNoetherian (base k K X) :=
    LocallyOfFiniteType.isLocallyNoetherian (base k K X ↘ Spec (.of K))
  have := ideal_finite I
  exact finite_cohomology k K X _ n

theorem finite_layer_cohomology [IrreducibleSpace (base k K X)] (j n : ℕ) :
    FiniteDimensional K (Cohomology (layer (base k K X) j) n) := by
  have := proper k K X
  have : IsLocallyNoetherian (base k K X) :=
    LocallyOfFiniteType.isLocallyNoetherian (base k K X ↘ Spec (.of K))
  obtain ⟨hq, hf⟩ := layer_coherent (base k K X) j
  exact finite_cohomology k K X _ n

theorem finite_reduced_cohomology [IrreducibleSpace (base k K X)] (j n : ℕ) :
    let T := base k K X
    FiniteDimensional K (Cohomology (reducedLayer T j) n) := by
  intro T
  have := finite_layer_cohomology k K X j n
  apply (T.nilradical.subschemeι.moduleFinite_cohomology_pushforward_iff K _ n).mp
  exact Module.Finite.equiv (cohomologyBaseLinearEquivOfIso K (layerIso T j) n)

omit [IsRegular X] in
theorem filtration_vanishes :
    letI := irreducible k K X hK
    filtration (base k K X) (depth (base k K X)) = ⊥ := by
  have := irreducible k K X hK
  have := proper k K X
  have : IsLocallyNoetherian (base k K X) :=
    LocallyOfFiniteType.isLocallyNoetherian (base k K X ↘ Spec (.of K))
  exact filtration_last _ (generic_injective k K X hK)

theorem euler_layers :
    let T := base k K X
    letI := irreducible k K X hK
    eulerCharBelow k X (𝟙_ X.Modules) 2 =
      ∑ j ∈ Finset.range (depth T), eulerCharBelow K T.nilradical.subscheme
        (reducedLayer T j) 2 := by
  intro T
  have := irreducible k K X hK
  have := proper k K X
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (T ↘ Spec (.of K))
  exact (euler k K X).symm.trans (euler_sum K T (affine_cover k K X)
    (fun _ n ↦ finite_ideal_cohomology k K X _ n) (generic_injective k K X hK))

end Curves.ConstantExtension
