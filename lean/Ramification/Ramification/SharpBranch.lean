/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpArtin
public import Ramification.SharpGenus
public import Ramification.PolePoint
public import Curves.PlacePoint

/-! # The three branch factors for the two covers -/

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

open TauCeti Curve

def PoleFactor (P : Place k (RatFunc k)) (n : ℕ) : Prop :=
  let _ := s.cover.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  let _ := d.curve
  let _ := d.regular
  let _ := d.hDominant
  let _ := d.hFinite
  let _ := d.hOver
  ∃ x : closedPoints d.Z, onClosed d.h x = modelPoint (projectiveLine.functionFieldEquiv k) P ∧
    differentExponent k d.h d.separable x = (n + 1) * (p - 1) ∧
    ∀ t, Real.exp (-separableLocalLoss k d.h d.separable x t) =
      EvenSigns.geometric p (↑(n + 1) * t) / p

theorem Source.pole_factor {r : RatFunc k} (h : ArtinPresentation s d r)
    (P : Place k (RatFunc k)) {n : ℕ} (hn : ¬ p ∣ n) (hr : P.ord r = -(n : ℤ)) :
    PoleFactor s d P n := by
  let _ := s.cover.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hDominant
  have := d.hFinite
  have := d.hOver
  have : CharP (projectiveLine k).functionField p :=
    charP_of_injective_algebraMap (algebraMap k (projectiveLine k).functionField).injective p
  obtain ⟨w, hw, _, _⟩ := h
  have hpos := Nat.pos_of_ne_zero (show n ≠ 0 from fun h0 ↦ hn (h0 ▸ dvd_zero _))
  exact above_pole k d.h d.separable (d.degree.trans s.degrees.1).le hw hn _
    (modelPoint_inverse (projectiveLine.functionFieldEquiv k) P hpos hr)

theorem Source.first_infty {a : k} (h : First a p e s.E) :
    PoleFactor s d (Place.infty k) 1 :=
  s.pole_factor d (s.first_artin d h) _ (Fact.out : p.Prime).not_dvd_one
    (by rw [Place.ord_infty, RatFunc.intDegree_X, Nat.cast_one])

theorem Source.second_infty (h : Second k p e s.E) :
    PoleFactor s d (Place.infty k) 1 :=
  s.pole_factor d (s.second_artin d h) _ (Fact.out : p.Prime).not_dvd_one
    (by rw [infinity_order, Nat.cast_one])

theorem Source.second_origin (he : 0 < e) (h : Second k p e s.E) :
    PoleFactor s d (origin k) (p ^ e - 1) :=
  s.pole_factor d (s.second_artin d h) _ (prime_to_order he) (origin_order k _)

end Ramification.Sharp
