/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerProducts

/-! # Comparing the two defects in a tower of pure covers -/

@[expose] public section
noncomputable section

open Module

namespace Curves.PowerSpan

variable {k D C : Type*} [Field k] [CommRing D] [CommRing C]
  [Algebra k D] [Algebra k C] [Algebra D C] [IsScalarTower k D C]
  {B : Type*} [CommRing B] [Algebra k B] {p e : ℕ}
  (f : B →ₐ[k] D) (g : D →ₐ[k] C)

theorem lower_bound [IsDomain D] [FaithfulSMul D C] [ExpChar D p]
    [Free D C] [Module.Finite D C]
    [FiniteDimensional k (B ⧸ defect k p f)]
    [FiniteDimensional k (B ⧸ defect k (p * p ^ e) ((IsScalarTower.toAlgHom k D C).comp f))]
    (hl : Lifts k (p * p ^ e) C) (hl' : Lifts k (p ^ e) D)
    (h : ∀ x : C, x ^ (p * p ^ e) ∈ ((IsScalarTower.toAlgHom k D C).comp f).range)
    (a : D) (ha : a ≠ 0) (hd : ∀ b, a ^ p * f b ∈ powers k p D) :
    finrank D C * finrank k (B ⧸ defect k p f) ≤
      finrank k (B ⧸ defect k (p * p ^ e) ((IsScalarTower.toAlgHom k D C).comp f)) := by
  obtain ⟨b, hb⟩ := classes k p f
  have hr := pow_pos (expChar_pos D p) e
  have H := independent_products (mul_pos (expChar_pos D p) hr) hl (finBasis D C)
    (hb.pow hr hl') a ha (fun j ↦ by
      rw [pow_mul, ← mul_pow]
      exact pow_mem_mul (hd (b j)))
  simpa using card_le_defect _ H (product_mem_range f h (finBasis D C) b _)

omit [Algebra D C] [IsScalarTower k D C] in
theorem upper_bound [Nontrivial C]
    [FiniteDimensional k (D ⧸ defect k (p ^ e) g)]
    [FiniteDimensional k (B ⧸ defect k (p ^ e * p) (g.comp f))]
    (hp : 0 < p) (hl : Lifts k p C) (h : ∀ d, d ^ p ∈ f.range) :
    finrank k (D ⧸ defect k (p ^ e) g) ≤
      finrank k (B ⧸ defect k (p ^ e * p) (g.comp f)) := by
  obtain ⟨b, hb⟩ := classes k (p ^ e) g
  have hm (i) : g (b i) ^ p ∈ (g.comp f).range := by
    obtain ⟨x, hx⟩ := h (b i)
    exact ⟨x, (congrArg g hx).trans (map_pow g _ _)⟩
  simpa using card_le_defect _ (hb.pow hp hl) hm

omit [Algebra D C] [IsScalarTower k D C] in
theorem span_step [ExpChar C p] {r : ℕ}
    (h : ∀ d, g d ∈ powers k r C) {x : D} (hx : x ∈ powers k p D) :
    g x ∈ powers k (r * p) C := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, rfl⟩ := hy
    rw [map_pow]
    simpa only [pow_one] using pow_mem_mul (p := p) (e := 1) (h y)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

theorem zero_iff {r : ℕ} [FiniteDimensional k (B ⧸ defect k r f)] :
    finrank k (B ⧸ defect k r f) = 0 ↔ ∀ b, f b ∈ powers k r D := by
  rw [finrank_zero_iff]
  constructor
  · intro h b
    exact (Submodule.Quotient.mk_eq_zero (defect k r f)).mp (Subsingleton.elim
      ((defect k r f).mkQ b) 0)
  · intro h
    have hz : ∀ x : B ⧸ defect k r f, x = 0 := by
      intro x
      obtain ⟨b, rfl⟩ := (defect k r f).mkQ_surjective x
      exact (Submodule.Quotient.mk_eq_zero (defect k r f)).mpr (h b)
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

omit [Algebra D C] [IsScalarTower k D C] in
theorem zero_comp [ExpChar C p] {r : ℕ}
    [FiniteDimensional k (B ⧸ defect k p f)] [FiniteDimensional k (D ⧸ defect k r g)]
    [FiniteDimensional k (B ⧸ defect k (r * p) (g.comp f))]
    (hf : finrank k (B ⧸ defect k p f) = 0) (hg : finrank k (D ⧸ defect k r g) = 0) :
    finrank k (B ⧸ defect k (r * p) (g.comp f)) = 0 :=
  (zero_iff _).mpr fun b ↦ span_step g ((zero_iff _).mp hg) ((zero_iff _).mp hf b)

end Curves.PowerSpan
