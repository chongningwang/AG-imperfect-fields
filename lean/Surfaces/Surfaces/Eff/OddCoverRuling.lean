/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OddCoverResolution
public import Surfaces.Eff.RuledReduction

/-! # Rulings on odd height-one covers -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

open RegularSurface

variable [Infinite k] {A : Model k} {m : ℕ} {H : SchemeWeilDivisor A.X}

namespace NegativeRuling

variable (g : NegativeRuling k A.X A.K) (can : CanonicalModel A)
  (odd : 2 < p) (nef : ∀ i, 0 ≤ row A.regular i (-A.K))
  (nonneg : ∀ i, 0 ≤ row A.regular i H) (big : 0 < A.regular.pairing H H)
  (base : ∃ M, A.regular.line (A.K + H) = pullback g.g M)

include g can odd nef nonneg big base

theorem no_alpha_odd (hm : 0 < m) (c : AlphaCover k p (m • H)) :
    False := by
  have := c.b.characteristic
  obtain ⟨r⟩ := c.resolve_odd odd can
  obtain ⟨U, test⟩ := g.test A.regular
  obtain ⟨b, j, fac⟩ := g.factor r.R.regular (cover_program c.b.F).stein r.map c.b.v r.square
  obtain ⟨J, jr⟩ := r.R.regular.line_surjective (pullback r.map (A.regular.line (-A.K)))
  obtain ⟨D, dr⟩ := r.R.regular.line_surjective (pullback r.map (A.regular.line H))
  have nj := r.nef nef jr
  have nd := r.nef nonneg dr
  obtain ⟨high, pos⟩ := r.big_nef test nonneg big dr
  obtain ⟨M, line⟩ := base
  have lift : r.R.regular.line (-J + D) = pullback b.g (pullback j M) := by
    rw [r.R.regular.line_add, line_neg, jr, dr, ← pullback_inv, ← line_neg, neg_neg,
      ← pullback_mul, ← A.regular.line_add, line, pullback_comp, pullback_comp, fac]
  have eq := b.vertical r.R.regular lift
  rw [map_add, map_neg, neg_add_eq_zero] at eq
  have comp : r.R.regular.line (r.K + r.B) = r.R.regular.line (-(J + ((p - 1) * m) • D)) := by
    have e : A.K - (p - 1) • (m • H) = -(-A.K + ((p - 1) * m) • H) := by
      rw [mul_smul]
      abel
    rw [r.lift, pullback_comp, e, line_neg, A.regular.line_add, line_nsmul, line_neg r.R.regular,
      r.R.regular.line_add, line_nsmul, jr, dr, pullback_inv, pullback_mul, pullback_pow]
  have hp := (Fact.out : p.Prime).one_lt
  have pn : 0 < (p - 1) * m := Nat.mul_pos (by omega) hm
  obtain ⟨one, all⟩ := b.comparison r.model.serre nj nd high (pos b) eq r.eff pn comp
  have u := le_mul_of_one_le_right (Nat.zero_le (p - 1)) hm
  omega

end NegativeRuling

variable {L : LineBundleClass A.X}

theorem NegativeRuling.exception_odd (r : NegativeRuling k A.X A.K)
    (can : CanonicalModel A) (odd : 2 < p) (nef : A.AntiNef)
    (num : NumTrivial k A.X L) (ne : L ≠ 1) :
    GenusOneException A r := by
  obtain ⟨D, eff, ⟨M, rep⟩, nn, irreg, sq, cond⟩ :=
    r.find_twist A.serre (r.positive_genus A.serre num ne)
  obtain ⟨U, t⟩ := r.test A.regular
  have ks := t.nef_square A.serre nef
  rw [map_neg A.regular.pairing, LinearMap.neg_apply, map_neg, neg_neg] at ks
  by_contra flat
  have pos : 0 < A.regular.pairing (-A.K + D) (-A.K + D) := by
    simp only [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
      A.regular.pairing_comm D A.K, sq]
    unfold GenusOneException at flat
    omega
  have nonneg (i) : 0 ≤ row A.regular i (-A.K + D) := by
    rw [map_add]; exact add_nonneg (nef i) (nn i)
  have high : 0 < A.regular.middle (-(-A.K + D)) := by
    obtain ⟨ω, dual, line⟩ := can
    rwa [A.regular.middle_dual dual line, sub_neg_eq_add, add_neg_cancel_left]
  obtain ⟨m, last⟩ := last_of_eventually (nef_vanishing can t nonneg pos) high
  obtain ⟨c⟩ := last.cover (p := p)
  exact r.no_alpha_odd can odd nef nonneg pos ⟨M, by rwa [add_neg_cancel_left]⟩ last.positive c

variable {h : RegularSurface k X} {ω : InvertibleSheaf X} {P : LineBundleClass X}

theorem ResolvedChange.split_case_odd (m : ResolvedChange h p ω)
    (odd : 2 < p) {r : NegativeRuling m.b.F m.A.Y m.K}
    {H V : SchemeWeilDivisor m.A.Y} (b : SplitBoundary m.model r H V)
    (num : NumTrivial k X P) :
    P ^ p = 1 ∨ FlatRuling m.model r ∧ V = 0 ∧ m.A.regular.pairing H H = 0 := by
  have := m.b.characteristic
  rcases b.reduce (cover_program m.b.F) ⟨m.Ω, m.canonical, m.rep⟩ with
    ⟨Z, run, can, nef, t, e⟩ | rest
  · have := m.b.infinite_base
    obtain ⟨g, M, _, _, n, eq, _⟩ := discrepancy_descent run (m.pull num)
    have triv : M = 1 := by
      by_contra ne
      exact e (t.exception_odd can odd nef n ne)
    exact .inl (m.descend (by rw [eq, triv, pullback_one]))
  exact .inr rest

end Surfaces.Eff
