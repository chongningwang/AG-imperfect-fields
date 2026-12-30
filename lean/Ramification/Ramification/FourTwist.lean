/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourSquares

/-! # Geometric genera and smooth normalized twists -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module
open Sharp Curves Ramification.Curve

attribute [local instance] line_regular lineModel_regular

variable [CharP k 2] {a : k} {S T : Finset k}
  (s : Source k 2 1) (h : Equations a S T s.E) (d : SeparableFactor k s.cover)

include h

theorem geometric_genus :
    let _ := geometric s h
    geometricGenus k s.curve = S.card := by
  intro _
  obtain ⟨F, _, _, _, _, _, _, hc, hg⟩ := geometric_genus_model s.curve (lineEquiv k s.E)
  obtain ⟨_, _, hx⟩ := common_coordinate (k := k) (E := s.E) (K := AlgebraicClosure k) (F := F)
  rw [hg, ← perfect_power_genus _ _ 2, square_genus (equations_extend hx hc h)]
  exact Finset.card_map _

theorem twist_genus :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    d.Z.genus k = S.card := by
  intro _ _ _
  have := geometric s h
  exact (SeparableFactor.power_genus d (p := 2) (e := 1) s.degrees.2.1
    (lineEquiv k s.E)).trans (square_genus h)

theorem twist_smooth :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    Smooth (d.Z ↘ Spec (.of k)) := by
  intro _ _
  have := d.curve
  have := geometric s h
  exact (geometricGenus_comparison k s.cover (p := 2) (e := 1) s.degrees.2.1 d).2.mp
    ((geometric_genus s h).trans (twist_genus s h d).symm)

theorem presentation : ArtinPresentation s d (rhs S) := by
  obtain ⟨_, _, hz, _, _⟩ := h
  exact s.artin d (rhs_degree S) hz

theorem pole {P : Place k (RatFunc k)} (hP : P ∈ poles S) : PoleFactor s d P 1 :=
  s.pole_factor d (presentation s h d) P (by decide) (by simpa using poles_order hP)

end Ramification.Four
