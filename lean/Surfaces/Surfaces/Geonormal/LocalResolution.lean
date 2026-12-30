/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ResolutionGenus
public import Surfaces.Eff.RegularVanishing
public import Surfaces.Eff.NormalInputs
import Surfaces.Red.Models.Resolution.Strict
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! # Localizing a resolution at a normal surface point -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Eff
open TauCeti.IsLocalRing Order

namespace Surfaces.Geonormal.Taylor

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
  [IsIntegrallyClosed R] {X W Z : Scheme.{u}}

/-- A modification of a normal local surface is an isomorphism away from the
closed point. The non-generic stalks there are discrete valuation rings. -/
theorem modification_punctured_iso [IsIntegral Z] (p : Z ⟶ Spec (.of R)) [IsModification p]
    (dim : ringKrullDim R = 2) : IsIso (p ∣_ puncturedSpectrum R) := by
  apply p.le_isoLocus_iff.mp
  intro y hy
  have val : ValuationRing ((Spec (.of R)).presheaf.stalk y) := by
    by_cases h : IsMax y
    · rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax h]
      exact inferInstanceAs (ValuationRing (Spec (.of R)).functionField)
    have ne : y.asIdeal ≠ IsLocalRing.maximalIdeal R :=
      fun eq ↦ (mem_puncturedSpectrum_iff R y).mp hy (PrimeSpectrum.ext eq)
    have ht : coheight y = 1 := by
      refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (coheight_ne_zero.mpr h))
      rw [← idealHeight_eq_coheight]
      have := y.isPrime
      exact punctured_height_le_one dim ne
    have := IsNormalScheme.isDiscreteValuationRing_stalk y ht
    infer_instance
  exact p.mem_isoLocus_iff.mpr (Surfaces.Red.Modification.iso_near p y)

/-- The actual pullback of a regular modification along a flat preimmersion
from a normal local surface supplies a reference resolution. -/
def ReferenceResolution.ofPullback [IsIntegral X] [IsIntegral W] [IsRegular W]
    {π : W ⟶ X} [IsModification π] {j : Spec (.of R) ⟶ X} [Flat j] [IsPreimmersion j]
    {v : Z ⟶ W} {p : Z ⟶ Spec (.of R)} (sq : IsPullback v p π j)
    (dim : ringKrullDim R = 2) : ReferenceResolution R := by
  have := flat_modification sq
  have := isNoetherian_of_finiteType p
  have : Flat v := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsPreimmersion v := MorphismProperty.of_isPullback sq.flip inferInstance
  have reg : IsRegular Z := by
    refine ⟨fun z ↦ ?_⟩
    let e := RingEquiv.ofBijective _ (QuadraticTransform.flat_stalk_bijective v z)
    exact IsRegularLocalRing.of_ringEquiv e
  have := (IsModification.birational p).irreducibleSpace
  have int := isIntegral_of_irreducibleSpace_of_isReduced Z
  exact ⟨Z, int, reg, p, inferInstance, modification_punctured_iso p dim⟩

variable [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X] {x : X}

set_option backward.isDefEq.respectTransparency.types false in
/-- The neighborhood can be embedded as an open in a larger resolved model. -/
def ReferenceResolution.ofOpenModel (U : X.Opens) (hx : x ∈ U)
    {Y : Scheme.{u}} [IsIntegral Y] (i : U.toScheme ⟶ Y) [IsOpenImmersion i]
    [IsIntegral W] [IsRegular W] (π : W ⟶ Y) [IsModification π]
    (dim : ringKrullDim (X.presheaf.stalk x) = 2) :
    ReferenceResolution (X.presheaf.stalk x) := by
  have := QuadraticTransform.stalk_flat U.toScheme ⟨x, hx⟩
  have : Flat (U.fromSpecStalkOfMem x hx) := by
    unfold Scheme.Opens.fromSpecStalkOfMem
    erw [Spec.map_inv]
    infer_instance
  have : IsPreimmersion (U.fromSpecStalkOfMem x hx) := by
    unfold Scheme.Opens.fromSpecStalkOfMem
    erw [Spec.map_inv]
    infer_instance
  exact ofPullback (IsPullback.of_hasPullback π (U.fromSpecStalkOfMem x hx ≫ i)) dim

/-- Localize a resolution defined on any open neighborhood of the point. -/
def ReferenceResolution.ofNeighborhood (U : X.Opens) (hx : x ∈ U)
    [IsIntegral W] [IsRegular W] (π : W ⟶ U.toScheme) [IsModification π]
    (dim : ringKrullDim (X.presheaf.stalk x) = 2) :
    ReferenceResolution (X.presheaf.stalk x) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  exact ofOpenModel U hx (𝟙 U.toScheme) π dim

variable (K : Type u) [Field K] [IsAlgClosed K]

omit [AlgebraicGeometry.IsIntegral X] in
/-- The project's projective resolution input suffices when a neighborhood
embeds as an open in a normal projective surface. -/
theorem ReferenceResolution.exists_of_projective_model (U : X.Opens) (hx : x ∈ U)
    {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y] (i : U.toScheme ⟶ Y)
    [IsOpenImmersion i] (β : Y ⟶ Spec (.of K)) [IsProper β] (dy : topologicalKrullDim Y = 2)
    (amp : ∃ L : LineBundleClass Y, L.IsAmple) (resolve : ResolutionExists K)
    (dim : ringKrullDim (X.presheaf.stalk x) = 2) :
    Nonempty (ReferenceResolution (X.presheaf.stalk x)) := by
  obtain ⟨A⟩ := resolve β dy amp
  have := A.regular.integral
  have := A.regular.proper
  have := isNoetherian_of_finiteType (A.Y ↘ Spec (.of K))
  have : IsRegular A.Y := ⟨A.regular.regular⟩
  exact ⟨ofOpenModel U hx i A.σ dim⟩

omit [IsLocallyNoetherian X] in
/-- Theorem 8.3 from a regular modification of a neighborhood. Neither a chosen
local resolution nor a hypothesis on the exceptional locus is needed. -/
theorem local_geometric_genus_of_neighborhood
    [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {p : ℕ} [CharP K p] (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ IsLocalRing.maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2))
    (U : X.Opens) (hx : x ∈ U) [IsIntegral W] [IsRegular W]
    (π : W ⟶ U.toScheme) [IsModification π] :
    ∃ resolve : Nonempty (ReferenceResolution (X.presheaf.stalk x)),
      HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ localGeometricGenus K resolve := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  exact ⟨⟨ReferenceResolution.ofNeighborhood U hx π (surface_stalk_dim K dim closed)⟩,
    local_geometric_genus_bound K large dim closed sing D ht hit ci _⟩

end Surfaces.Geonormal.Taylor
