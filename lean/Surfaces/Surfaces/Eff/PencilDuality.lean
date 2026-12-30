/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilConstants
public import Surfaces.Eff.PencilRank
public import Surfaces.Eff.CurveTrace
public import Surfaces.Eff.FiniteTrace

/-! # Duality for a finite pencil over the field of constants -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory projectiveLine

namespace Surfaces.Eff

universe u

namespace Pencil

open FiniteDuality

noncomputable abbrev omega (K : Type u) [Field K] : InvertibleSheaf (projectiveLine K) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (-2),
    inferInstance⟩

/-- The trace on the projective line is represented by the negative second twist. -/
theorem line_dualizing (K : Type u) [Field K] :
    DualizingAt K (projectiveLine K) 1 (omega K).obj := by
  have : IsNormalScheme (projectiveLine K) := by
    constructor <;> intro x <;> infer_instance
  obtain ⟨L, dual⟩ := CurveTrace.exists_trace (bijective_baseRingToGlobalSections K)
    ⟨_, TauCeti.SymmetricAlgebra.isAmple_twistingSheaf K (Fin 2 → K) one_pos⟩
  have deg := dual.degree
  rw [LineBundleClass.eulerDegree_mk, genus_eq_zero, finrank_cohomology_zero_trivial] at deg
  obtain ⟨e⟩ := (nonempty_iso_twistingSheaf_iff K L (-2)).mpr (by norm_num at deg; exact deg)
  exact dual.iso e.symm

variable {K : Type u} [Field K] {E : Scheme.{u}} [E.Over (Spec (.of K))]
    (f : E ⟶ projectiveLine K) [f.IsOver (Spec (.of K))] [IsFinite f]
    {W : E.Modules} [W.IsFinitePresentation]

/-- The comparison is induced by the trace, so the underlying module isomorphism
retains the multiplication pairing needed for generation. -/
theorem duality (hw : DualizingAt K E 1 W) :
    ∃ t : (pushforward f).obj W ⟶ (omega K).obj,
      Represents f t ∧ IsIso (comparison f t) := by
  have : IsNoetherian E := isNoetherian_of_finiteType f
  let D := affineCover (projectiveLine K)
  have := dual_fp f (omega K).obj D
  have := dualizing f D (line_dualizing K)
  obtain ⟨e⟩ := trace_unique (k := K) (X := E) (n := 1) (R := W)
    (S := dual f (omega K).obj D) hw this
  let t := (pushforward f).map e.hom ≫ counit f (omega K).obj D
  have rep : Represents f t := by
    intro M qc
    have h := (bijective f (omega K).obj D M).comp
      (Iso.homCongr (Iso.refl M) e).bijective
    simpa only [t, Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Functor.map_comp, Category.assoc] using h
  have : (algebraSheaf f).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f (unit E)
  exact ⟨t, rep, comparison_iso f t rep⟩

theorem duality_over_ground {k : Type u} [Field k] [E.Over (Spec (.of k))]
    [IsProper (E ↘ Spec (.of k))] (amp : HasAmpleLine E)
    (con : Function.Bijective (baseRingToGlobalSections K E)) (hw : DualizingAt k E 1 W) :
    ∃ t : (pushforward f).obj W ⟶ (omega K).obj,
      Represents f t ∧ IsIso (comparison f t) :=
  duality f (hw.of_exact_constants amp con)

end Pencil

end Surfaces.Eff
