/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReconstructionLog

/-! # Degree and coprimality of the cleared logarithmic derivatives -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Reconstruction

variable {p q : ℕ} {P Q : ℚ[X]}

theorem den_degree (P : ℚ[X]) : (den P).natDegree ≤ 2 * P.natDegree := by
  refine (natDegree_mul_le).trans ?_
  simp only [realPoly, coe_mapRingHom, natDegree_map, reverse_natDegree]
  omega

theorem num_degree (q : ℕ) (P : ℚ[X]) : (num q P).natDegree ≤ 2 * P.natDegree := by
  have aux (F G : ℝ[X]) (hf : F.natDegree ≤ P.natDegree)
      (hg : G.natDegree ≤ P.natDegree) :
      (X * F.derivative * G).natDegree ≤ 2 * P.natDegree := by
    by_cases hz : F.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hz]
      simp
    have := natDegree_derivative_le F
    have hx : (X * F.derivative).natDegree ≤ 1 + F.derivative.natDegree :=
      natDegree_X (R := ℝ) ▸ natDegree_mul_le
    exact natDegree_mul_le.trans (by omega)
  have h₁ : (realPoly P).natDegree ≤ P.natDegree := natDegree_map_le
  have h₂ : (realPoly P.reverse).natDegree ≤ P.natDegree :=
    natDegree_map_le.trans (by rw [reverse_natDegree]; omega)
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le (aux _ _ h₁ h₂) (aux _ _ h₂ h₁))))
    ((natDegree_C_mul_le _ _).trans (den_degree P)))

theorem coprime_den (h : IsDeltaFactor p P) (k : IsDeltaFactor p Q) (ne : Q ≠ P) :
    IsCoprime (realPoly P) (den Q) := by
  have hd : IsCoprime P Q := by
    apply h.irreducible.coprime_iff_not_dvd.mpr
    intro hu
    exact ne (normalized_associated one_ne_zero k.normalized h.normalized
      ((k.irreducible.dvd_iff.mp hu).resolve_left h.irreducible.not_isUnit))
  exact (hd.map realPoly).mul_right ((h.coprime k).map realPoly)

/-- Reduction modulo P leaves a unit multiple of X P' P*. -/
theorem coprime_num (hq : 0 < q) (h : IsDeltaFactor p P) :
    IsCoprime (realPoly P) (num q P) := by
  have hx : IsCoprime P X := (irreducible_X.coprime_iff_not_dvd.mpr
    (mt X_dvd_iff.mp h.constant_pos.ne')).symm
  have hd : IsCoprime P P.derivative := h.irreducible.separable
  have hr : IsCoprime (realPoly P) (realPoly P).derivative := by
    rw [realPoly, coe_mapRingHom, derivative_map]
    exact hd.map realPoly
  have ht := (hx.map realPoly).mul_right hr
  simp only [realPoly, coe_mapRingHom, map_X] at ht
  have hu : IsUnit (C (-(q : ℝ))) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (neg_ne_zero.mpr (by positivity)))
  have hc : IsCoprime (realPoly P) (C (-(q : ℝ))) := by
    obtain ⟨a, ha⟩ := hu.dvd (a := 1)
    exact ⟨0, a, by rw [zero_mul, zero_add, mul_comm, ← ha]⟩
  have hh := hc.mul_right (ht.mul_right ((h.coprime h).map realPoly))
  convert hh.add_mul_right_right
    (C (slope q P) * realPoly P.reverse -
      C (-(q : ℝ)) * (X * (realPoly P.reverse).derivative)) using 1
  simp only [num, den, realPoly, coe_mapRingHom]
  ring

end Ramification.Reconstruction
