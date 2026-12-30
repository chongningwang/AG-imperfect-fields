/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.SingularLocus
import all Surfaces.Geonormal.GeometricChains

/-! # Theorem 8.3 with resolution assumed only at the given point -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Geonormal

universe u

/-- The sole extra input for Theorem 8.3. Only the spectrum of this particular
local ring must admit a proper birational modification with regular source. -/
@[expose] def HasLocalResolution (R : Type u) [CommRing R] : Prop :=
  ∃ (W : Scheme.{u}) (_ : IsRegular W) (π : W ⟶ Spec (.of R)), IsModification π

open Taylor

/-- On a normal local surface the modification already resolves the puncture
isomorphically. No choice of resolution is part of the input. -/
theorem HasLocalResolution.reference {R : Type u} [CommRing R] [IsLocalRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (resolve : HasLocalResolution R) (dim : ringKrullDim R = 2) :
    Nonempty (ReferenceResolution R) := by
  obtain ⟨W, reg, π, modif⟩ := resolve
  have := (IsModification.birational π).irreducibleSpace
  have int := isIntegral_of_irreducibleSpace_of_isReduced W
  exact ⟨⟨W, int, reg, π, inferInstance, modification_punctured_iso π dim⟩⟩

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
  [IsNormalScheme X] [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
  {x : X}

/-- Geometric genus at a singular point of a normal surface, using the
existence of a regular modification of its local spectrum. -/
noncomputable def geometricGenusAt (dim : topologicalKrullDim X = 2) (sing : Singular x)
    (resolve : HasLocalResolution (X.presheaf.stalk x)) : ℕ := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact localGeometricGenus K (resolve.reference
    (surface_stalk_dim K dim (sing.isClosed (X ↘ Spec (.of K)) dim)))

/-- Every reference resolution computes this number as the dimension of
the first cohomology of the structure sheaf. -/
theorem geometricGenusAt_eq (dim : topologicalKrullDim X = 2) (sing : Singular x)
    (resolve : HasLocalResolution (X.presheaf.stalk x))
    (M : ReferenceResolution (X.presheaf.stalk x)) :
    geometricGenusAt K dim sing resolve = M.h1Dim K := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact localGeometricGenus_eq K _
    (surface_stalk_dim K dim (sing.isClosed (X ↘ Spec (.of K)) dim)) M

/-- Theorem 8.3. The complete intersection hypothesis uses one minimal
power series presentation. The type A conclusion gives the completed equation
xy + t^n. The only additional assumption is local resolution at x. -/
theorem theorem_8_3 [IsAlgClosed K] {p : ℕ} [CharP K p] (large : 7 ≤ p)
    (dim : topologicalKrullDim X = 2) (sing : Singular x)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ maximalIdeal _) (hit : D t = 1)
    (resolve : HasLocalResolution (X.presheaf.stalk x)) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ geometricGenusAt K dim sing resolve := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have closed := sing.isClosed (X ↘ Spec (.of K)) dim
  exact local_geometric_genus_bound K large dim closed sing D ht hit ci
    (resolve.reference (surface_stalk_dim K dim closed))

end Surfaces.Geonormal
