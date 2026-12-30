/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpModels
public import Ramification.SharpPoles
public import Curves.ArtinLine

/-! # The explicit separable factors of the two covers -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} (s : Source k p e)

open Curves

variable [Fact p.Prime] [CharP k p]

open IntermediateField
attribute [local instance] line_regular lineModel_regular

variable (d : SeparableFactor k s.cover)

def ArtinPresentation (r : RatFunc k) : Prop :=
  let _ := s.cover.functionFieldMap.hom.toAlgebra
  let _ := d.curve
  let _ := d.hDominant
  let _ := d.h.functionFieldMap.hom.toAlgebra
  ∃ w : d.Z.functionField, w ^ p - w = d.h.functionFieldMap.hom (lineFunction r) ∧
    adjoin (projectiveLine k).functionField {w} = ⊤ ∧
    IsGalois (projectiveLine k).functionField d.Z.functionField

theorem Source.artin {r : RatFunc k} (hr : r.intDegree = 1) {z : s.E}
    (hz : z ^ p - z = algebraMap (RatFunc k) s.E r) : ArtinPresentation s d r := by
  have : CharP (projectiveLine k).functionField p :=
    charP_of_injective_algebraMap (algebraMap k (projectiveLine k).functionField).injective p
  exact d.artin_presentation s.degrees.1 (line_artin_root hz) (line_obstruction
    (show r.intDegree = ↑(1 : ℕ) by simpa using hr) (Fact.out : p.Prime).not_dvd_one)

theorem Source.first_artin {a : k} (h : First a p e s.E) : ArtinPresentation s d RatFunc.X := by
  obtain ⟨_, _, z, _, _, hz, _⟩ := h
  exact s.artin d RatFunc.intDegree_X hz

theorem Source.second_root (h : Second k p e s.E) :
    ∃ z : s.E, z ^ p - z = algebraMap (RatFunc k) s.E (rhs k (p ^ e)) := by
  have : CharP s.E p := charP_of_injective_algebraMap (algebraMap k s.E).injective p
  obtain ⟨u, w, hw, hu, _⟩ := h
  refine ⟨w ^ p ^ e, ?_⟩
  rw [← pow_mul, mul_comm _ p, pow_mul, ← sub_pow_char_pow, hw, add_pow_char_pow,
    inv_pow, ← pow_mul, mul_comm (p ^ e - 1), pow_mul, hu, rhs, map_add, map_inv₀, map_pow]

theorem Source.second_artin (h : Second k p e s.E) :
    ArtinPresentation s d (rhs k (p ^ e)) := by
  obtain ⟨z, hz⟩ := s.second_root h
  exact s.artin d (two_pole_degree k _) hz

end Ramification.Sharp
