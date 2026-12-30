/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.OddIndex
public import Surfaces.Eff.OddCoverRuling
public import Surfaces.Eff.Power
public import Surfaces.Eff.FlatExclusion

/-! # Case C in odd characteristic -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

open RegularSurface

variable {h : RegularSurface k X} {ω : InvertibleSheaf X} {L : LineBundleClass X}

/-- The flat alternative contracts no curves. Its modification is an isomorphism,
so Albanese triviality transfers without eliminating a rational map. -/
theorem ResolvedChange.flat_albanese (m : ResolvedChange h p ω)
    (r : NegativeRuling m.b.F m.A.Y m.K) (flat : FlatRuling m.model r)
    (tr : TrivialAlbanese k X) : TrivialAlbanese m.b.F m.A.Y := by
  have := m.A.regular.integral
  have := finite_of_no_exceptional m.A.regular m.A.σ (m.flat_clear r flat)
  have := IsModification.isIso_of_isFinite m.A.σ
  exact ((m.b.trivial_iff h).mpr tr).descend m.A.regular.constants
    (inv m.A.σ) (𝟙 _) (by rw [Category.comp_id, IsIso.inv_comp_eq]; exact m.A.comm.symm)

theorem ResolvedChange.power_odd [Infinite k] (m : ResolvedChange h p ω) (odd : 2 < p)
    (roots : FullRoots m.b) (can : IsCanonical k X ω) (num : NumTrivial k X (LineBundleClass.mk ω))
    (tr : TrivialAlbanese k X) (line : NumTrivial k X L) : L ^ p = 1 := by
  have := m.A.regular.integral
  have := m.A.regular.proper
  have := isNoetherian_of_finiteType (m.A.Y ↘ Spec (.of m.b.F))
  have := m.b.characteristic
  by_contra bad
  rcases m.program (cover_program m.b.F) (by omega) with ruled | ⟨Z, run, pt⟩
  case inr => exact bad (m.positive_case_odd odd run.reaches pt line)
  obtain ⟨r⟩ := ruled
  have sec (j) (pos : 0 < m.delta j) (one : horizontalDegree (onPrime r.g j) = 1) :=
    (m.section_nonnegative can num line bad r one pos).1
  have flat : FlatRuling m.model r := by
    rcases split_alternative (A := m.model) (r := r) (D := m.delta) m.cycle.full_effective
      (m.cycle.total_degree r) m.delta_num sec with ⟨H, V, -, b⟩ | ⟨i, fix⟩
    · exact ((m.split_case_odd odd b line).resolve_left bad).1
    have n := mt (m.descend (L := L)) bad
    have one := m.cycle.odd_section r (by omega) (m.pull line) n
      (i := i) (show 0 < m.delta i by rw [fix.coeff]; decide) (by rw [fix.two]; decide)
    exact ((show (1 : ℕ) ≠ 2 by decide) (one.symm.trans fix.two)).elim
  have alt := m.flat_albanese r flat tr
  have pole : ∃ b : r.B, Nonempty (PoleRelation m.b.F p b) :=
    pole_relation (r.base_constants m.A.regular)
      (r.nonsmooth_genus_one m.A.regular alt flat.exception.1)
  obtain ⟨b, ⟨rel⟩⟩ := pole
  obtain ⟨w⟩ := m.pole_data roots r rel
  exact flat.no_pole m.cycle.full_effective m.delta_num (m.flat_clear r flat)
    ⟨b, closed_codim m.b.F rel.closed⟩ w

/-- The exponent bound for all numerically trivial lines, including over imperfect
fields of infinite imperfection degree. -/
theorem line_power_odd (odd : 2 < p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (tr : TrivialAlbanese k X) (line : NumTrivial k X L) :
    L ^ p = 1 := by
  obtain ⟨F, _, _, _, fin, Y, _, g, M, s, rfl, q⟩ := FieldLimit.with_line p h L
  obtain ⟨Ω, can'⟩ := CanonicalExistence.canonicalExists F s
  have nn' := FieldLimit.nonnormal q nn
  have := infinite_of_nonnormal s nn'
  have num' := FieldLimit.canonical q h s can can' num
  obtain ⟨m, roots, -⟩ := full_resolution_odd odd fin s can' num' nn'
  have bound := m.power_odd odd roots can' num' (FieldLimit.trivial q s tr)
    (FieldLimit.numerical q h s line)
  rw [← pullback_pow, bound, pullback_one]

omit [Fact p.Prime] in
/-- Eff 1.1(C) for every odd characteristic. -/
theorem caseC_odd (odd : 2 < p) (h : RegularSurface k X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) (nn : ¬ GeomNormal k X) (tr : TrivialAlbanese k X) :
    (7 ≤ p → mk ω = 1) ∧ (p = 2 ∨ p = 3 ∨ p = 5 → mk ω ^ p = 1) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le k p (by omega)⟩
  have num := (numTrivial_mk ω).mpr test
  exact ⟨fun large ↦ line_trivial_ge_seven large h can num nn num,
    fun _ ↦ line_power_odd odd h can num nn tr num⟩

end Surfaces.Eff
