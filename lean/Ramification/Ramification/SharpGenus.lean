/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpPoles
import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Exact constants and genus of the second field -/

@[expose] public section
noncomputable section

open IntermediateField TauCeti TauCeti.Place TauCeti.AlgebraicGeometry

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

omit [CharP k p] in
theorem prime_to_order (he : 0 < e) : ¬ p ∣ p ^ e - 1 := by
  intro hd
  have hp := (Fact.out : p.Prime)
  apply hp.not_dvd_one
  apply (Nat.dvd_add_right hd).mp
  rw [Nat.sub_add_cancel (pow_pos hp.pos e)]
  exact dvd_pow_self p he.ne'

variable {E : Type u} [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] {w : E}
  (hg : adjoin (RatFunc k) {w} = ⊤)
  (hw : w ^ p - w = algebraMap (RatFunc k) E (rhs k (p ^ e)))

include hg hw

theorem exact_constants : IsIntegrallyClosedIn k E := by
  apply isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole
    (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc p hg hw (infty k)
  refine ⟨0, ?_⟩
  rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, sub_zero, infinity_order]
  exact ⟨by decide, by rw [dvd_neg]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one⟩

theorem field_genus (he : 0 < e) : 2 * genus k E = p ^ e * (p - 1) := by
  classical
  let m := fun P : Place k (RatFunc k) ↦ if P = origin k then p ^ e - 1 else 1
  have hp := (Fact.out : p.Prime)
  have hn := (origin_ne_infty k).symm
  have hg' := two_mul_genus_eq_of_exists_reduced_artinSchreier_poles_ratFunc p hg hw
    {origin k, infty k} m (by simp)
    (by
      intro P hP
      refine ⟨0, ?_⟩
      rw [zero_pow hp.ne_zero, sub_zero, sub_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl
      · simp [origin_order, m]
      · rw [infinity_order]; simp [m, hn])
    (by
      intro P _
      unfold m
      split
      · exact prime_to_order he
      · exact hp.not_dvd_one)
    (by
      intro P hP
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hP
      exact ⟨0, by simpa [zero_pow hp.ne_zero] using regular_elsewhere hP.1 hP.2 (p ^ e)⟩)
  have hcalc : 2 * (genus k E : ℤ) = (↑p - 1) * (↑p : ℤ) ^ e := by
    simpa [origin_ne_infty, origin_degree, m, hn, Nat.cast_sub (pow_pos hp.pos e)] using hg'
  rw [mul_comm (p ^ e)]
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ℤ), ← Nat.cast_sub hp.pos, ← Nat.cast_mul] at hcalc
  exact_mod_cast hcalc

omit hg hw in
theorem second_invariants (he : 0 < e) (h : Second k p e E) :
    IsIntegrallyClosedIn k E ∧ 2 * genus k E = p ^ e * (p - 1) := by
  obtain ⟨_, _, w, hg', hw'⟩ := second_presentation h
  exact ⟨exact_constants (e := e) hg' hw', field_genus (e := e) hg' hw' he⟩

omit hg hw in
theorem second_genus (he : 0 < e) (h : Second k p e E) :
    genus k E = p ^ e * (p - 1) / 2 := by
  rw [← (second_invariants he h).2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end Ramification.Sharp
