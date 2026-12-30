/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.WeightedConductor
public import Ramification.StabilizedRecovery
public import Curves.DefectStep

/-! # Growth of the conductor at an inseparable residue field -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

variable {p e : ℕ} [Fact p.Prime] [CharP k p]

open Module Curves.PowerSpan

theorem defect_tate (h : FieldPowers f (p ^ e)) (hd : fieldDegree f = p ^ e)
    (x : closedPoints X) (hn : localDefect k f (p ^ e) x.val ≠ 0) :
    (p - 1) * finrank k (Y.residueField (f x.val)) ≤ 2 * localDefect k f (p ^ e) x.val := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have := expChar_of_injective_algebraMap (algebraMap k Y.functionField).injective p
  have hs : IsPurelyInseparable Y.functionField X.functionField :=
    (isPurelyInseparable_iff_pow_mem _ p).mpr fun z ↦ ⟨e, h z⟩
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  have hK := frobenius_powers k p e
  obtain ⟨ν, hn', hf, hm, ha⟩ := twist_modification k f p e hs hd
  obtain ⟨hi, hp⟩ := Curves.HasPowers.of_baseChange _ ν (square k k X) hK
  have hw : StalkPowers ν (p ^ e) := fun y ↦ hp y.val
  rw [twist_delta k p e hK f ν _ ha hi] at hn ⊢
  let y := onClosed f x
  have hc := twist_conductor k k X ν hK hi hw y
  have hpos : 0 < localConductor k ν hi y := by
    change completedDelta ν k y.val ≠ 0 at hn
    exact Nat.pos_of_ne_zero fun he ↦ by rw [he, mul_zero] at hc; omega
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos
    (conductor_tate k k X ν hK hi hw y))).trans_eq hc

theorem defect_prime (h : FieldPowers f p) (hd : fieldDegree f = p)
    (x : closedPoints X) (hn : localDefect k f p x.val ≠ 0) :
    (p - 1) * finrank k (Y.residueField (f x.val)) ≤ 2 * localDefect k f p x.val := by
  simpa only [pow_one] using defect_tate k f (p := p) (e := 1)
    (by rwa [pow_one]) (by rwa [pow_one]) x (by rwa [pow_one])

theorem defect_growth (h : FieldPowers f (p ^ (e + 1))) (hd : fieldDegree f = p ^ (e + 1))
    (x : closedPoints X) (hn : localDefect k f (p ^ (e + 1)) x.val ≠ 0)
    (hs : ¬ Algebra.IsSeparable k (Y.residueField (f x.val))) :
    p ^ e * (p - 1) * finrank k (Y.residueField (f x.val)) ≤
      2 * localDefect k f (p ^ (e + 1)) x.val := by
  induction e generalizing Y with
  | zero =>
    rw [pow_zero, one_mul]
    exact defect_tate k f h hd x hn
  | succ e ih =>
    obtain ⟨Z, hz, hc, hr, π, g, h₁, h₂, h₃, h₄, h₅, h₆, he, hπ, hg, dπ, dg⟩ :=
      h.factor_degree k f hd
    subst f
    have := geometric_cover π k
    by_cases hu : localDefect k g p (π x.val) = 0
    · obtain ⟨hp, hl⟩ := defect_upper k π g hπ hg dπ dg h hd x hu hn
      have hd' := residue_step k π g hg dg x hu hs
      rw [pow_succ p e]
      exact lower_zero hl hd' (ih π hπ dπ hp (nonsep_source k g _ hs))
    · rw [mul_assoc]
      exact lower_positive (defect_lower k π g hπ hg dπ dg h hd x)
        (defect_prime k g hg dg (onClosed π x) hu)

variable [Algebra k k] [(base k k X).IsCurveOver k]
  (hK : Curves.HasPowers (p ^ e) (algebraMap k k))
  (ν : Y ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν]
  (hx : (p : Γ(X, ⊤)) = 0)
  (ha : f ≫ ν ≫ projection k k X = X.iterateFrobenius p hx e)
  (hi : Function.Injective ν) (hw : StalkPowers ν (p ^ e))
  (h : FieldPowers f (p ^ e)) (hd : fieldDegree f = p ^ e) (he : 0 < e)

include hK ha hi hw h hd he in
theorem conductor_growth (y : closedPoints Y) (hn : completedDelta ν k y.val ≠ 0)
    (hs : ¬ Algebra.IsSeparable k (Y.residueField y.val)) :
    p ^ (e - 1) * (p - 1) ≤ localConductor k ν hi y := by
  have sur : Function.Surjective f :=
    Set.range_eq_univ.mp (f.isClosedMap.isClosed_range.dense_iff.mp f.denseRange)
  obtain ⟨z, hz⟩ := sur y.val
  obtain ⟨x, rfl⟩ := (closedFiberEquiv f y).symm ⟨z, hz⟩
  have := Curves.finite_residueField k (onClosed f x)
  apply Nat.le_of_mul_le_mul_right _
    (finrank_pos (R := k) (M := Y.residueField (onClosed f x).val))
  rw [mul_comm (localConductor ..), twist_conductor k k X ν hK hi hw]
  change completedDelta ν k (f x.val) ≠ 0 at hn
  have ht := twist_delta k p e hK f ν hx ha hi x.val
  change _ ≤ 2 * completedDelta ν k (f x.val)
  rw [← ht] at hn ⊢
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  exact defect_growth k f h hd x hn hs

include hK ha hi hw h hd he in
theorem separable_at_support [GeometricallyIntegral (Y ↘ Spec (.of k))]
    (j : k →+* AlgebraicClosure k)
    (hj : j.comp (algebraMap k k) =
      (let _ := Algebra.id k; algebraMap k (AlgebraicClosure k)))
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p ^ e * (p - 1))
    (y : closedPoints Y) (hn : completedDelta ν k y.val ≠ 0) :
    Algebra.IsSeparable k (Y.residueField y.val) := by
  have hp := Fact.out (p := p.Prime)
  apply separable_of_conductor_lower k k X ν hK hi hw j hj
    (mul_pos (pow_pos hp.pos (e - 1)) (Nat.sub_pos_of_lt hp.one_lt)) _ y
    (conductor_growth k f hK ν hx ha hi hw h hd he y hn)
  rwa [mul_right_comm, ← pow_succ, Nat.sub_add_cancel he]

end Ramification.Curve
