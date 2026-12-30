/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpBranch
public import Ramification.SharpTwists
public import Ramification.LineLossSum
public import Ramification.Bivariate

/-! # Separable contributions of the two covers in Proposition 4.7 -/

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

open Curve

omit [CharP k p] in
theorem Source.inseparable (he : 0 < e) : ¬ Separable s.cover :=
  inseparable_of_degree k s.cover (Fact.out : p.Prime) he s.degrees.2.1

theorem Source.first_separable {a : k} (he : 0 < e) (h : First a p e s.E) (t : ℝ) :
    Real.exp (-separablePart k s.cover t) = EvenSigns.geometric p (2 * t) / p := by
  classical
  let _ := s.cover.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k s.cover
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hDominant
  have := d.hFinite
  have := d.hOver
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := s.first_geometric he h
  have := ConstantExtension.geometric_cover d.π k
  let _ := d.h.functionFieldMap.hom.toAlgebra
  have hd := d.degree.trans s.degrees.1
  rw [separablePart_eq k s.cover (s.inseparable he) d]
  obtain ⟨x, _, hx, heq⟩ := s.first_infty d h
  rw [line_loss_sum k d.h d.separable {x} ?_, Finset.sum_singleton]
  · simpa using heq t
  · intro _
    have hp := (Fact.out : p.Prime).pos
    rw [Finset.sum_singleton, hx, hd, s.first_twist_genus he h d]
    push_cast [Nat.cast_sub hp]
    ring

theorem Source.second_separable (he : 0 < e) (h : Second k p e s.E) (t : ℝ) :
    Real.exp (-separablePart k s.cover t) =
      EvenSigns.geometric p (2 * t) / p *
        (EvenSigns.geometric p (↑(p ^ e : ℕ) * t) / p) := by
  classical
  let _ := s.cover.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k s.cover
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hDominant
  have := d.hFinite
  have := d.hOver
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := s.second_geometric he h
  have := ConstantExtension.geometric_cover d.π k
  let _ := d.h.functionFieldMap.hom.toAlgebra
  have hd := d.degree.trans s.degrees.1
  rw [separablePart_eq k s.cover (s.inseparable he) d]
  obtain ⟨x, hxi, hx, hxe⟩ := s.second_infty d h
  obtain ⟨y, hyo, hy, hye⟩ := s.second_origin d he h
  have hne : x ≠ y := by
    intro hxy
    rw [hxy, hyo] at hxi
    exact origin_ne_infty k (modelPoint_injective _ hxi)
  have hp := (Fact.out : p.Prime).pos
  have hq := Nat.sub_add_cancel (show 1 ≤ p ^ e from pow_pos hp e)
  rw [line_loss_sum k d.h d.separable {x, y} ?_, Finset.sum_pair hne, neg_add,
    Real.exp_add, hxe, hye, hq]
  · norm_num
  · intro _
    have hg : 2 * (d.Z.genus k : ℤ) = ↑(p ^ e * (p - 1) : ℕ) := by
      exact_mod_cast s.second_twist_genus d he h
    rw [Finset.sum_pair hne, hx, hy, hd, hq, hg]
    push_cast [Nat.cast_sub hp]
    ring

end Ramification.Sharp
