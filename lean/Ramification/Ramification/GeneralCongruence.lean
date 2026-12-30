/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GeneralResidue
public import Curves.Tate

/-! # Proposition 6.4 for a signed Euler characteristic difference -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

open Filter Topology Polynomial

universe u

namespace Ramification

theorem euler_modEq {p q : ℕ} {D C R : ℤ} (hq : 0 < q) (hd : p - 1 ∣ q - 1)
    (ht : ((p - 1 : ℕ) : ℤ) ∣ 2 * D) (hc : R = q * C - 2 * D) :
    2 * D / ((p - 1 : ℕ) : ℤ) ≡ ((q - 1) / (p - 1) : ℕ) * R [ZMOD q] := by
  let a := 2 * D / ((p - 1 : ℕ) : ℤ)
  let b := (q - 1) / (p - 1)
  have ha : ((p - 1 : ℕ) : ℤ) * a = 2 * D := Int.mul_ediv_cancel' ht
  have hb : ((p - 1 : ℕ) : ℤ) * b + 1 = q := by
    exact_mod_cast (Nat.mul_div_cancel' hd ▸ Nat.sub_add_cancel hq : (p - 1) * b + 1 = q)
  rw [Int.modEq_iff_dvd]
  refine ⟨(b : ℤ) * C - a, ?_⟩
  change (b : ℤ) * R - a = _
  rw [hc, ← ha]
  linear_combination a * hb.symm

end Ramification

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem tate_eulerDifference : ((p - 1 : ℕ) : ℤ) ∣ 2 * eulerDifference k f := by
  by_cases hs : Separable f
  · rw [eulerDifference, intermediateEuler, ite_eq_left hs, sub_self, mul_zero]
    exact dvd_zero _
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k f
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πOver
  have := d.πFinite
  have := expChar_of_injective_algebraMap (algebraMap k d.Z.functionField).injective p
  obtain ⟨e, hd, _⟩ := d.degree_pow p
  rw [eulerDifference, intermediateEuler_eq k f hs d]
  exact tate_euler k p d.π (FieldPowers.of_purelyInseparable d.π d.purelyInseparable hd)

theorem corrected_residue :
    generalResidue k f p - 2 * linearCorrection k f p =
      (p ^ insepExponent k f p : ℕ) *
        ((sourceTerm k (X := X) p (insepExponent k f p)).polynomial.natDegree : ℤ) -
      2 * eulerDifference k f := by
  rw [generalResidue]
  ring

theorem general_congruence :
    let q := p ^ insepExponent k f p
    2 * eulerDifference k f / ((p - 1 : ℕ) : ℤ) ≡
      ((q - 1) / (p - 1) : ℕ) * (generalResidue k f p - 2 * linearCorrection k f p)
        [ZMOD q] :=
  euler_modEq (pow_pos (Fact.out : p.Prime).pos _) (Nat.sub_one_dvd_pow_sub_one p _)
    (tate_eulerDifference k f p) (corrected_residue k f p)

theorem general_congruence_of_degree {e : ℕ}
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
          Field.finInsepDegree Y.functionField X.functionField = p ^ e) :
    2 * eulerDifference k f / ((p - 1 : ℕ) : ℤ) ≡
      ((p ^ e - 1) / (p - 1) : ℕ) * (generalResidue k f p - 2 * linearCorrection k f p)
        [ZMOD (p ^ e : ℕ)] := by
  have h := general_congruence k f p
  dsimp only at h
  rwa [insepExponent_eq k f p hd] at h

end Ramification.Curve
