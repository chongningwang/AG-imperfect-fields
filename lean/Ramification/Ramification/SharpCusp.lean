/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpSupport

/-! # The unique branch and its loss on a rational normalized twist -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves Curves.Modification
open Module IsLocalRing IntermediateField

universe u

namespace Ramification.Sharp

open Ramification.Curve

variable {k : Type u} [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (hi : Function.Injective ν) {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e)

theorem cusp_local (hp : StalkPowers ν (p ^ e)) (w : closedPoints V)
    (hr : finrank k (V.residueField w.val) = 1)
    (hd : 2 * completedDelta ν k w.val = p ^ e * (p - 1))
    {t : V.presheaf.stalk w.val} (ht : Irreducible t)
    (htp : t ^ p ∈ (stalkAlg k ν w.val).range)
    (hts : t ^ (p ^ e + 1) ∈ (stalkAlg k ν w.val).range) :
    normalizationLocalLoss ν _ k hi (pow_pos (Fact.out : p.Prime).pos e) hp w =
      Cusp.cuspLoss k p he := by
  have := closedPoint_dvr k w
  have := (completed_spec ν k w.val (fun _ h ↦ hi h)).1
  have hr' := completed_residue k w hr
  have := Module.finite_of_finrank_pos (hr'.symm ▸ one_pos : 0 < finrank k
    (ResidueField (completedStalk w.val)))
  exact Cusp.recognized_loss (completed_uniformizer ht) hr' he
    (completed_power k ν _ htp) (completed_power k ν _ hts) hd (completed_powers ν _ k hi hp w)

omit [IsRegular V] [CharP k p] in
theorem positive_drop (hd : 2 * deltaSum k ν hi = p ^ e * (p - 1)) :
    deltaSum k ν hi ≠ 0 := by
  intro hz
  rw [hz, mul_zero] at hd
  exact (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos e)
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)).ne' hd.symm

variable {E : Type u} [Field E] [Algebra k E] (g : V.functionField →ₐ[k] E)
  {z : V.functionField} (hz : Transcendental k z) (hg : adjoin k {z} = ⊤)
  {x y : E} {a : k} (hx : g z ^ p = x ^ p ^ e)
  (hy : y ^ p ^ e = algebraMap k E a + g z ^ (p ^ e + 1))
  (h : ∀ (w : V) (b : V.presheaf.stalk w) (ξ : E),
    g (algebraMap _ V.functionField b) = ξ ^ p ^ e → b ∈ (stalkAlg k ν w).range)

include hi he hz hg hx hy h

omit [Fact p.Prime] [CharP k p] in
theorem cusp_point (i : RatFunc k ≃ₐ[k] V.functionField) (hi' : i RatFunc.X = z)
    (w : closedPoints V) (hw : completedDelta ν k w.val ≠ 0) :
    w = rationalZero i ∧ ∃ t : V.presheaf.stalk w.val, Irreducible t ∧
      t ^ p ∈ (stalkAlg k ν w.val).range ∧ t ^ (p ^ e + 1) ∈ (stalkAlg k ν w.val).range := by
  have := stalk_local k ν w.val
  let j := IsScalarTower.toAlgHom k (V.presheaf.stalk w.val) V.functionField
  obtain ⟨t, ht, hn, hp, hs⟩ := chart_support (stalkAlg k ν w.val) j g
    (dvd_pow_self p he.ne') hx hy (h w.val) (IsFractionRing.injective _ _) hz hg
    (closedPoint_charts k w z) (fun ha ↦ hw (completedDelta_of_surjective k ν hi _ ha))
  obtain ⟨heq, hu⟩ := rationalZero_unique w i (t := t) (ht.trans hi'.symm) hn
  exact ⟨heq, t, hu, hp, hs⟩

theorem cusp_summary (hp : StalkPowers ν (p ^ e))
    (hd : 2 * deltaSum k ν hi = p ^ e * (p - 1)) :
    (∀ w : closedPoints V, completedDelta ν k w.val ≠ 0 →
      Algebra.IsSeparable k (V.residueField w.val)) ∧
    normalizationLoss ν _ k hi (pow_pos (Fact.out : p.Prime).pos e) hp = Cusp.cuspLoss k p he ∧
    branchDeltas k ν hi = {p ^ e * (p - 1) / 2} := by
  obtain ⟨i, hi'⟩ := coordinate_equiv hz hg
  have H := cusp_point ν hi he g hz hg hx hy h i hi'
  have hw : ∀ w : closedPoints V, completedDelta ν k w.val ≠ 0 → w = rationalZero i :=
    fun w hn ↦ (H w hn).1
  have hr := rationalZero_degree i
  have hn := positive_drop ν hi hd
  have heq := delta_at ν hi _ hw hn
  obtain ⟨t, ht, ht', ht''⟩ := (H _ (heq.symm ▸ hn)).2
  refine ⟨rational_support ν _ hw hr, ?_, ?_⟩
  · rw [loss_at ν hi _ hw hr hn]
    exact cusp_local ν hi he hp _ hr (by rw [heq, hd]) ht ht' ht''
  · rw [deltas_at ν hi _ hw hr hn, ← hd, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end Ramification.Sharp

namespace Ramification.Sharp

open Ramification.Curve

variable {k : Type u} [Field k] {X Z W : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e)
  (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π] [Surjective π]
  (ν : Z ⟶ W) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν]
  (r : W ⟶ X) [IsDominant r] (hx : (p : Γ(X, ⊤)) = 0)

theorem cusp_twist (fac : π ≫ ν ≫ r = X.iterateFrobenius p hx e)
    (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e))
    (hd : 2 * deltaSum k ν hi = p ^ e * (p - 1)) {a : k}
    (hc : let g := π.functionFieldAlgHom k
      ∃ z : Z.functionField, Transcendental k z ∧ adjoin k {z} = ⊤ ∧
        ∃ x y : X.functionField, g z ^ p = x ^ p ^ e ∧
          y ^ p ^ e = algebraMap k _ a + g z ^ (p ^ e + 1)) :
    (∀ w : closedPoints Z, completedDelta ν k w.val ≠ 0 →
      Algebra.IsSeparable k (Z.residueField w.val)) ∧
    normalizationLoss ν _ k hi (pow_pos (Fact.out : p.Prime).pos e) hp = Cusp.cuspLoss k p he ∧
    branchDeltas k ν hi = {p ^ e * (p - 1) / 2} := by
  obtain ⟨z, hz, hg, x, y, h1, h2⟩ := hc
  exact cusp_summary ν hi he (π.functionFieldAlgHom k) hz hg h1 h2
    (PowerSpan.regular_power_mem k p e π ν r hx fac) hp hd

end Ramification.Sharp
