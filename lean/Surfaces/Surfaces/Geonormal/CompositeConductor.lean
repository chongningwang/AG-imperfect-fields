/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ConductorDivisor
public import Surfaces.Red.Canonical.Global
import Surfaces.Eff.RegularVanishing
import all Surfaces.Geonormal.ConductorTower
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-! # The composite normalization and its divisorial conductor -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff

namespace Surfaces.Geonormal

universe u
variable {X Y : Scheme.{u}} {k K : Type u} [Field k] [Field K]

section Change
variable [Algebra k K] {r : Y ⟶ X} {f : X ⟶ Spec (.of k)}

/-- The second normalization followed by the scalar extension of the first is a
modification of the geometric base change. -/
theorem composite_modification [IsIntegral X] [IsIntegral Y] [IsProper f]
    [IsModification r] (gi : GeometricallyIntegral f)
    (M : NormalizedChange K (Spec.algebraMap k K) (r ≫ f)) :
    IsModification (M.π ≫ scalarMap r f K) := by
  have := gi.geometrically_isIntegral _ _ _
    (IsPullback.of_hasPullback f (Spec.algebraMap k K))
  have := flat_modification (scalarSquare r f K)
  have := pullback_of_geometrically
    (modification_reduced (r := r) (f := f) inferInstance).geometrically_isReduced
      K (Spec.algebraMap k K)
  have := M.integral
  have := normalized_modification M
  infer_instance

theorem composite_over (M : NormalizedChange K (Spec.algebraMap k K) (r ≫ f)) :
    (M.π ≫ scalarMap r f K) ≫ pullback.snd f (Spec.algebraMap k K) =
      M.π ≫ pullback.snd (r ≫ f) (Spec.algebraMap k K) := by
  rw [Category.assoc, scalarMap, IsPullback.lift_snd]

/-- Injectivity can be checked after composing with the projection to the
original surface, where both stages are already homeomorphisms. -/
theorem composite_homeomorph [IsIntegral X] [IsIntegral Y] [IsProper f]
    [IsModification r] (gi : GeometricallyIntegral f)
    (M : NormalizedChange K (Spec.algebraMap k K) (r ≫ f))
    {W : Scheme.{u}} (j : X ⟶ W) (first : IsHomeomorph (r ≫ j))
    (last : IsHomeomorph (M.π ≫ pullback.fst (r ≫ f) (Spec.algebraMap k K))) :
    IsHomeomorph (M.π ≫ scalarMap r f K) := by
  have := composite_modification (r := r) gi M
  let ν := M.π ≫ scalarMap r f K
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨ν.continuous, ν.isClosedMap, ?_, ν.surjective⟩
  have eq : ν ≫ pullback.fst f (Spec.algebraMap k K) ≫ j =
      (M.π ≫ pullback.fst (r ≫ f) (Spec.algebraMap k K)) ≫ (r ≫ j) := by
    unfold ν
    rw [Category.assoc, ← Category.assoc (scalarMap r f K), ← (scalarSquare r f K).w]
    simp only [Category.assoc]
  intro x y e
  apply (first.comp last).injective
  change ((M.π ≫ pullback.fst _ _) ≫ (r ≫ j)) x = ((M.π ≫ pullback.fst _ _) ≫ (r ≫ j)) y
  rw [← eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, e]
  rfl

end Change

variable [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]

/-- The divisorial part before division by p−1, tested on every local generator. -/
def DivisorialPart (I : Y.IdealSheafData) (E : SchemeWeilDivisor Y) : Prop :=
  ∀ i : CodimensionOnePoint Y, ∀ a : Y.presheaf.stalk (i : Y), a ≠ 0 →
    I.stalkIdeal i = Ideal.span {a} → Y.ord (algebraMap _ Y.functionField a) (i : Y) = E i

omit [IsNormalScheme Y] in
theorem HasConductorOrders.divisorialPart {I : Y.IdealSheafData} {p : ℕ}
    {D : SchemeWeilDivisor Y} (ord : HasConductorOrders I p D) :
    DivisorialPart I ((p - 1) • D) := by
  intro i a ha eq
  obtain ⟨b, hb, eb, ob⟩ := ord i
  rw [Finsupp.smul_apply, nsmul_eq_mul, ← ob]
  have same := eq.symm.trans eb
  exact le_antisymm (ord_le_of_dvd i hb (Ideal.span_singleton_le_span_singleton.mp same.ge))
    (ord_le_of_dvd i ha (Ideal.span_singleton_le_span_singleton.mp same.le))

open Scheme.Modules

/-- The finite adjunction for the negative, unscaled conductor. The target can
be nonnormal, so the normal-target trace comparison does not apply. -/
def ConductorAdjunction (ν : Y ⟶ X) [IsFinite ν] : Prop :=
  let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  ∀ E : SchemeWeilDivisor Y, DivisorialPart (sourceConductor ν) E →
    ∃ t : (pushforward ν).obj (-E).sheaf ⟶ (InvertibleSheaf.trivial X).obj,
      ∀ M : Y.Modules, Function.Bijective
        (fun b : M ⟶ (-E).sheaf ↦ (pushforward ν).map b ≫ t)

/-- Local divisibility constructs the divisor. Finite adjunction and the
canonical trace downstairs give the top trace on the normalization. -/
theorem composite_conductor [IsIntegral X] [IsNoetherian X]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    (ν : Y ⟶ X) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of K))]
    (homeo : IsHomeomorph ν) (can : IsCanonical K X (InvertibleSheaf.trivial X))
    {p : ℕ} (dvd : ConductorDivisible (sourceConductor ν) p)
    (adj : ConductorAdjunction ν) :
    let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
      fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    ∃ D : SchemeWeilDivisor Y, HasConductorOrders (sourceConductor ν) p D ∧
      Canonical.TopDual K Y (-((p - 1) • D)).sheaf := by
  intro dvr
  obtain ⟨D, ord⟩ := conductorDivisor_exists _ p (sourceConductor_generic ν) dvd
  obtain ⟨t, bij⟩ := adj _ ord.divisorialPart
  exact ⟨D, ord, Canonical.top_of_adjunction ν homeo can t bij⟩

end Surfaces.Geonormal
