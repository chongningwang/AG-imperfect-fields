/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpArithmetic
public import Ramification.SharpTwists

/-! # The genus and smoothness assertions of Proposition 4.7 -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} (s : Source k p e)

open Curves

variable [Fact p.Prime] [CharP k p]

open Ramification.Curve
attribute [local instance] line_regular lineModel_regular

variable (d : SeparableFactor k s.cover)

variable {a : k} (he : 0 < e) (ha : ∀ b : k, b ^ p ≠ a)

include he ha

theorem Source.first_total (h : First a p e s.E) :
    let _ := s.first_geometric he h
    2 * (geometricDeltas k s.curve).sum = p ^ e * (p - 1) := by
  intro _
  rw [s.first_delta_sum he h, s.first_arithmetic_genus he ha h]

theorem Source.first_singular (h : First a p e s.E) :
    ¬ Smooth (s.curve ↘ Spec (.of k)) := by
  have := s.first_geometric he h
  intro hs
  have ht := s.first_total he ha h
  dsimp only at ht
  rw [(geometricDeltas_zero k s.curve).mpr hs, Multiset.sum_zero, mul_zero] at ht
  have hp := (Fact.out : p.Prime).one_lt
  exact (Nat.mul_pos (pow_pos (by omega) _) (by omega : 0 < p - 1)).ne' ht.symm

theorem Source.first_drop_exact (h : First a p e s.E) :
    genusDrop k s.cover d = p ^ e * (p - 1) / 2 := by
  rw [s.first_drop d he h, ← s.first_arithmetic_genus he ha h,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem equal_arithmetic (r : Source k p e) (h : First a p e s.E) (hr : Second k p e r.E) :
    s.curve.genus k = r.curve.genus k :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((s.first_arithmetic_genus he ha h).trans (r.second_arithmetic_genus he hr).symm)

theorem genus_pair :
    ∃ s r : Source k p e, First a p e s.E ∧ Second k p e r.E ∧
      GeometricallyIntegral (s.curve ↘ Spec (.of k)) ∧
      GeometricallyIntegral (r.curve ↘ Spec (.of k)) ∧
      s.curve.genus k = r.curve.genus k ∧ r.curve.genus k = p ^ e * (p - 1) / 2 ∧
      ¬ Smooth (s.curve ↘ Spec (.of k)) ∧ Smooth (r.curve ↘ Spec (.of k)) ∧
      (∀ d : SeparableFactor k s.cover, genusDrop k s.cover d = p ^ e * (p - 1) / 2 ∧
        let _ := s.cover.functionFieldMap.hom.toAlgebra
        let _ := d.overK
        Smooth (d.Z ↘ Spec (.of k))) ∧
      (∀ d : SeparableFactor k r.cover, genusDrop k r.cover d = 0 ∧
        let _ := r.cover.functionFieldMap.hom.toAlgebra
        let _ := d.overK
        Smooth (d.Z ↘ Spec (.of k))) := by
  obtain ⟨s, hs⟩ := first_source a he
  obtain ⟨r, hr, _, _, hg⟩ := second_curve k p he
  exact ⟨s, r, hs, hr, s.first_geometric he hs, r.second_geometric he hr,
    equal_arithmetic s he ha r hs hr, hg, s.first_singular he ha hs, r.second_smooth he hr,
    fun d ↦ ⟨s.first_drop_exact d he ha hs, s.first_twist_smooth d he hs⟩,
    fun d ↦ ⟨r.second_drop d he hr, r.second_twist_smooth d he hr⟩⟩

end Ramification.Sharp
