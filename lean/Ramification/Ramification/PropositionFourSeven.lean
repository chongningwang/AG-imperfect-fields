/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpEquality

/-! # Proposition 4.7. Sharpness of genus and singularity recovery -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module
open Curves

universe u

namespace Ramification.Sharp

open Ramification.Curve
attribute [local instance] line_regular lineModel_regular

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]
  {a : k} (he : 0 < e) (ha : ∀ b : k, b ^ p ≠ a)
  (s r : Source k p e) (h : First a p e s.E) (hr : Second k p e r.E)

include he ha h hr in
/-- No larger modulus gives the same congruence for these two drops. -/
theorem sharp_modulus (d : SeparableFactor k s.cover) (d' : SeparableFactor k r.cover)
    (m : ℕ) (hm : p ^ e * (p - 1) / 2 < m) :
    ¬ genusDrop k s.cover d ≡ genusDrop k r.cover d' [MOD m] := by
  rw [s.first_drop_exact d he ha h, r.second_drop d' he hr, Nat.ModEq, Nat.mod_eq_of_lt hm,
    Nat.zero_mod]
  rw [← s.first_arithmetic_genus he ha h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  intro hz
  have hd := s.first_arithmetic_genus he ha h
  rw [hz, mul_zero] at hd
  exact (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos e)
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)).ne' hd.symm

include he ha h hr in
/-- In characteristic two both examples satisfy the weak bound in B(2). -/
theorem sharp_binary (hp : p = 2) :
    let _ := s.first_geometric he h
    let _ := r.second_geometric he hr
    (∀ δ ∈ geometricDeltas k s.curve, 2 * δ = p ^ e) ∧
    (∀ δ ∈ geometricDeltas k r.curve, 2 * δ ≤ p ^ e) ∧
    geometricDeltas k s.curve ≠ geometricDeltas k r.curve := by
  intro _ _
  rw [s.first_deltas he ha h, r.second_deltas he hr]
  have ht := s.first_total he ha h
  dsimp only at ht
  rw [s.first_deltas he ha h, Multiset.sum_singleton] at ht
  refine ⟨fun δ hδ ↦ ?_, by simp, by simp⟩
  rw [Multiset.mem_singleton.mp hδ, ht, hp]
  simp

include he ha h hr in
/-- Higher odd derivatives vanish even for the singular member of the pair. -/
theorem sharp_smoothness :
    let _ := s.first_geometric he h
    ¬ Smooth (s.curve ↘ Spec (.of k)) ∧
    HigherOddVanish (coverLoss k s.cover (fun _ ↦ inferInstance)) ∧
    ∀ δ ∈ geometricDeltas k s.curve, 2 * δ = p ^ e * (p - 1) := by
  intro _
  refine ⟨s.first_singular he ha h, ?_, ?_⟩
  · have := r.second_smooth he hr
    rw [equal_loss s he ha h r hr]
    exact coverLoss_vanish_of_smooth k r.cover _
  · have ht := s.first_total he ha h
    dsimp only at ht
    rw [s.first_deltas he ha h, Multiset.sum_singleton] at ht
    rw [s.first_deltas he ha h]
    exact fun δ hδ ↦ (Multiset.mem_singleton.mp hδ).symm ▸ ht

include he ha h hr in
theorem sharp_genus :
    let _ := s.first_geometric he h
    let _ := r.second_geometric he hr
    2 * s.curve.genus k = p ^ e * (p - 1) ∧
    2 * r.curve.genus k = p ^ e * (p - 1) ∧
    geometricGenus k s.curve ≠ geometricGenus k r.curve := by
  intro _ _
  refine ⟨s.first_arithmetic_genus he ha h, r.second_arithmetic_genus he hr, ?_⟩
  rw [s.first_geometric_genus he h]
  intro hz
  have hd := r.second_geometric_genus he hr
  dsimp only at hd
  rw [← hz, mul_zero] at hd
  exact (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos e)
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)).ne' hd.symm

/-- The covers come with their equations. Their degrees over the line are given by
`Source.degrees`. The last four fields record the failures at the recovery thresholds. -/
structure SharpPair (a : k) (s r : Source k p e) : Prop where
  first : First a p e s.E
  second : Second k p e r.E
  [geo₁ : GeometricallyIntegral (s.curve ↘ Spec (.of k))]
  [geo₂ : GeometricallyIntegral (r.curve ↘ Spec (.of k))]
  loss : coverLoss k s.cover (fun _ ↦ geo₁) = coverLoss k r.cover (fun _ ↦ geo₂)
  genus : s.curve.genus k = r.curve.genus k
  value : r.curve.genus k = p ^ e * (p - 1) / 2
  cusp : geometricDeltas k s.curve = {p ^ e * (p - 1) / 2}
  smooth : Smooth (r.curve ↘ Spec (.of k))
  twist₁ : ∀ d : SeparableFactor k s.cover, genusDrop k s.cover d = p ^ e * (p - 1) / 2 ∧
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    Smooth (d.Z ↘ Spec (.of k))
  twist₂ : ∀ d : SeparableFactor k r.cover, genusDrop k r.cover d = 0 ∧
    let _ := r.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    Smooth (d.Z ↘ Spec (.of k))
  modulus : ∀ (d : SeparableFactor k s.cover) (d' : SeparableFactor k r.cover)
    (m : ℕ), p ^ e * (p - 1) / 2 < m →
      ¬ genusDrop k s.cover d ≡ genusDrop k r.cover d' [MOD m]
  binary : p = 2 →
    (∀ δ ∈ geometricDeltas k s.curve, 2 * δ = p ^ e) ∧
    (∀ δ ∈ geometricDeltas k r.curve, 2 * δ ≤ p ^ e) ∧
    geometricDeltas k s.curve ≠ geometricDeltas k r.curve
  singular : ¬ Smooth (s.curve ↘ Spec (.of k)) ∧
    HigherOddVanish (coverLoss k s.cover (fun _ ↦ geo₁)) ∧
    ∀ δ ∈ geometricDeltas k s.curve, 2 * δ = p ^ e * (p - 1)
  geometric : 2 * s.curve.genus k = p ^ e * (p - 1) ∧
    2 * r.curve.genus k = p ^ e * (p - 1) ∧
    geometricGenus k s.curve ≠ geometricGenus k r.curve

include he ha in
/-- Proposition 4.7 over a field with a chosen element outside the Frobenius image. -/
theorem propositionFourSeven : ∃ s r : Source k p e, SharpPair a s r := by
  obtain ⟨s, r, hs, hr, gs, gr, hg, hv, _, smooth, ts, tr⟩ := genus_pair he ha
  exact ⟨s, r, hs, hr, equal_loss s he ha hs r hr, hg, hv, s.first_deltas he ha hs,
    smooth, ts, tr, sharp_modulus he ha s r hs hr, sharp_binary he ha s r hs hr,
    sharp_smoothness he ha s r hs hr, sharp_genus he ha s r hs hr⟩

end Ramification.Sharp
