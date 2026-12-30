/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CaseCFive
public import Surfaces.Eff.PositiveCase

/-! # The positive endpoint of a height-one change in odd characteristic -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

open RegularSurface

variable [Infinite k] {A : Model k} {n e m : ℕ} {T H D G : SchemeWeilDivisor A.X}

/-- The next index is at least three times the current one in odd characteristic. -/
theorem IndexRelation.vanishing_odd (rel : IndexRelation A H G n) (pt : PositiveEnd A)
    (mult : EffectiveMultiple A.regular H D e) (hn : 2 ≤ n) (le : e ≤ n)
    (odd : 2 < p) : A.regular.middle A.K = 0 := by
  by_contra nz
  have irreg : 0 < A.regular.middle (- -A.K) := by
    rw [neg_neg]
    exact (A.regular.middle_nonneg _).lt_of_ne (Ne.symm nz)
  obtain ⟨j, last⟩ := pt.last pt.anti irreg
  obtain ⟨c⟩ := last.cover (p := p)
  have := c.b.characteristic
  obtain ⟨r⟩ := c.resolve_odd odd pt.1
  have src : A.regular.pairing (-(A.K - (p - 1) • (j • (-A.K)))) =
      (indexFactor p j * n) • A.regular.pairing H +
      A.regular.pairing (indexFactor p j • G) := by
    rw [canonical_twist, rel.canonical, smul_add, mul_smul, map_nsmul]
  have bound := r.bound (cover_program c.b.F) pt (fun i ↦ by
    rw [map_nsmul]; exact smul_nonneg (Nat.zero_le _) (pt.anti i).le)
    (rel.positive pt) mult (scaled_effective rel.eff _) src
  have lo : 3 ≤ indexFactor p j := by
    unfold indexFactor
    have := Nat.mul_le_mul_right j (show 2 ≤ p - 1 by omega)
    have := last.positive
    omega
  have := Nat.mul_le_mul_right n lo
  omega

theorem IndexRelation.trivial_odd (rel : IndexRelation A H G n) (pt : PositiveEnd A)
    (mult : EffectiveMultiple A.regular H D e) (hn : 2 ≤ n) (le : e ≤ n)
    (odd : 2 < p) {L : LineBundleClass A.X} (num : NumTrivial k A.X L) :
    L = 1 := by
  obtain ⟨_, t⟩ := pt.2.2
  by_contra ne
  exact (t.irregular A.serre num ne).ne' (rel.vanishing_odd pt mult hn le odd)

theorem AlphaResolution.trivial_odd {c : AlphaCover k p T} (r : AlphaResolution A c)
    (odd : 2 < p) (pt : PositiveEnd A) (nef : ∀ i, 0 ≤ row A.regular i T)
    (pos : ∀ i, 0 < row A.regular i H) (mult : EffectiveMultiple A.regular H D e)
    (eff : ∀ i, 0 ≤ G i) (src : A.regular.pairing (-(A.K - (p - 1) • T)) =
      n • A.regular.pairing H + A.regular.pairing G)
    (hn : 2 ≤ n) (le : e ≤ n)
    {M : LineBundleClass r.R.Y} (num : NumTrivial c.b.F r.R.Y M) : M = 1 := by
  have := c.b.characteristic
  have := c.b.infinite_base
  obtain ⟨_, _, _, rel, mlt, -⟩ := r.relation pos mult eff src
  obtain ⟨_, t⟩ := r.test pt nef
  rcases surface_program (cover_program c.b.F) r.can t with ruling | ⟨Z, run, endpt⟩
  · obtain ⟨g⟩ := ruling
    exact rel.ruling_trivial t g hn num
  obtain ⟨f, L, _, _, nL, eq⟩ := run_descent run.reaches num
  obtain ⟨_, _, _, next, md, -⟩ := rel.transport mlt run
  rw [eq, next.trivial_odd endpt md hn le odd nL, pullback_one]

theorem PositiveEnd.cover_trivial_odd {L : LineBundleClass A.X} (pt : PositiveEnd A) (odd : 2 < p)
    (last : LastTwist A.regular (-A.K) m) (c : AlphaCover k p (m • (-A.K)))
    (num : NumTrivial k A.X L) : pullback c.b.f L = 1 := by
  obtain ⟨P, mult⟩ := pt.effective last
  have := c.b.characteristic
  obtain ⟨r⟩ := c.resolve_odd odd pt.1
  have le : m + 1 ≤ indexFactor p m := indexFactor_ge (Fact.out : p.Prime).one_lt
  apply r.inject
  exact r.trivial_odd odd pt (pt.nef_twist _) pt.anti mult (G := 0) (fun _ ↦ le_rfl)
    (by rw [canonical_twist, map_zero, add_zero]) ((Nat.succ_le_succ last.positive).trans le)
    le (r.pull num)

variable {h : RegularSurface k X} {ω : InvertibleSheaf X} {L : LineBundleClass X}

theorem ResolvedChange.positive_case_odd (m : ResolvedChange h p ω)
    (odd : 2 < p)
    {Z : Model m.b.F} (run : m.model.Reaches Z) (pt : PositiveEnd Z)
    (num : NumTrivial k X L) : L ^ p = 1 := by
  have := m.b.characteristic
  have := m.b.infinite_base
  obtain ⟨g, M, modif, -, n, eq, cmp⟩ := discrepancy_descent run (m.pull num)
  by_cases t : M = 1
  · exact m.descend (by rw [eq, t, pullback_one])
  obtain ⟨j, last⟩ := pt.last_canonical n t
  obtain ⟨c⟩ := last.cover (p := p)
  exact m.via_canonical g cmp last.positive c eq (pt.cover_trivial_odd odd last c n)

end Surfaces.Eff
