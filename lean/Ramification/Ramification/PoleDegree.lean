/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.PoleParameter

/-! # Total ramification forced by the pole order -/

@[expose] public section
noncomputable section

open IsDiscreteValuationRing hiding maximalIdeal
open IsLocalRing Module

namespace Ramification.ArtinSchreier

variable {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R]
  [IsLocalHom (algebraMap O R)] [Module.Finite O R] [Free O R]
  {p n : ℕ} [Fact p.Prime] {a : O} {x : R}
  (ha : addVal O a = n) (hn : ¬ p ∣ n) (hx : InverseRoot p (algebraMap O R a) x)

include ha hn hx

theorem index_dvd : p ∣ (maximalIdeal R).ramificationIdx O := by
  have hv : addVal R (algebraMap O R a) = ↑((maximalIdeal R).ramificationIdx O * n) := by
    rw [TauCeti.IsDiscreteValuationRing.addVal_algebraMap, ha, nsmul_eq_mul, Nat.cast_mul]
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun h ↦ hn (h ▸ dvd_zero _))
  have he := Ideal.ramificationIdx_pos O (maximalIdeal R)
  have hu : ¬ IsUnit (algebraMap O R a) := by rw [← addVal_eq_zero_iff, hv]; positivity
  have h := congrArg (addVal R) hx
  rw [addVal_pow, addVal_mul, addVal_eq_zero_iff.mpr (hx.unit hu), add_zero, hv,
    nsmul_eq_mul] at h
  have ht := congrArg ENat.toNat h
  rw [ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_natCast] at ht
  exact ((Fact.out : p.Prime).dvd_mul.mp ⟨_, ht.symm⟩).resolve_right hn

variable (hd : finrank O R ≤ p)
include hd

theorem pole_degree :
    (maximalIdeal R).ramificationIdx O = p ∧ finrank O R = p ∧
      finrank (ResidueField O) (ResidueField R) = 1 := by
  have he := Ideal.ramificationIdx_pos O (maximalIdeal R)
  have hl := Nat.le_of_dvd he (index_dvd ha hn hx)
  have hm := Dedekind.local_degree O R
  have hf := finrank_pos (R := ResidueField O) (M := ResidueField R)
  have hg := Nat.le_mul_of_pos_right ((maximalIdeal R).ramificationIdx O) hf
  rw [hm] at hg
  have ht := le_antisymm (hg.trans hd) hl
  refine ⟨ht, le_antisymm hd (hl.trans hg), ?_⟩
  exact Nat.eq_of_mul_eq_mul_left he (by rw [hm, mul_one]; omega)

theorem pole_order : addVal R (algebraMap O R a) = ↑(p * n) := by
  rw [TauCeti.IsDiscreteValuationRing.addVal_algebraMap, ha, (pole_degree ha hn hx hd).1,
    nsmul_eq_mul, Nat.cast_mul]

theorem pole_generator {s : R} (hs : Irreducible s) : Algebra.adjoin O {s} = ⊤ :=
  TauCeti.IsLocalRing.adjoin_eq_top_of_algebraMap_residueField_surjective_of_span_eq_maximalIdeal
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (pole_degree ha hn hx hd).2.2).2
    hs.maximalIdeal_eq.symm

theorem pole_parameter {T : O} (ht : Irreducible T) {b c : ℕ} (he : b * n = c * p + 1) :
    ∃ s : R, x ^ b = algebraMap O R T ^ c * s ∧ Algebra.adjoin O {s} = ⊤ := by
  have hT : addVal R (algebraMap O R T) = p := by
    rw [TauCeti.IsDiscreteValuationRing.addVal_algebraMap, addVal_uniformizer ht,
      (pole_degree ha hn hx hd).1, nsmul_eq_mul, mul_one]
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun h ↦ hn (h ▸ dvd_zero _))
  obtain ⟨s, hs, hu⟩ := parameter_exists hT (hx.order hn' (pole_order ha hn hx hd)) he
  exact ⟨s, hs, pole_generator ha hn hx hd hu⟩

end Ramification.ArtinSchreier
