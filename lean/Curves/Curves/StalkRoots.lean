/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.StalkPowers

/-! # Regular roots and the image of a normalized twist -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.PowerSpan

open Modification

theorem regular_root {D F : Type*} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Field F] [Algebra D F] [IsFractionRing D F] {q : ℕ} (hq : 0 < q)
    {x : F} {b : D} (h : x ^ q = algebraMap D F b) : ∃ c : D, c ^ q = b := by
  have hi : _root_.IsIntegral D x := .of_pow hq (by rw [h]; exact isIntegral_algebraMap)
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨c, IsFractionRing.injective D F (by rw [map_pow, hc, h])⟩

variable (k : Type u) [Field k] {X Z W : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [W.Over (Spec (.of k))]
  (p e : ℕ) [Fact p.Prime] [CharP k p]
  (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π]
  (ν : Z ⟶ W) [ν.IsOver (Spec (.of k))] [IsDominant ν]
  (r : W ⟶ X) [IsDominant r] (hx : (p : Γ(X, ⊤)) = 0)
  (ha : π ≫ ν ≫ r = X.iterateFrobenius p hx e)

omit [IsRegular X] [Z.IsCurveOver k] in
include ha in
theorem stalk_power_mem (x : X) (c : X.presheaf.stalk x) :
    c ^ p ^ e ∈ ((stalkAlg k π x).comp (stalkAlg k ν (π x))).range := by
  obtain ⟨i, hi⟩ := composite_power k p e π ν r hx ha x
  exact ⟨(r.stalkMap (ν (π x))).hom (i.symm c), (hi _).trans (by rw [i.apply_symm_apply])⟩

include ha in
theorem regular_power_mem [Surjective π] (w : Z) (b : Z.presheaf.stalk w)
    (ξ : X.functionField)
    (h : (π.functionFieldAlgHom k) (algebraMap (Z.presheaf.stalk w) Z.functionField b) =
      ξ ^ p ^ e) : b ∈ (stalkAlg k ν w).range := by
  obtain ⟨x, rfl⟩ := π.surjective w
  rw [Scheme.Hom.functionFieldAlgHom_apply] at h
  have hb : ξ ^ p ^ e = algebraMap (X.presheaf.stalk x) X.functionField (stalkAlg k π x b) :=
    h.symm.trans (π.functionFieldMap_algebraMap_stalk x b)
  obtain ⟨c, hc⟩ := regular_root (pow_pos (Fact.out : p.Prime).pos e) hb
  obtain ⟨a, ha'⟩ := stalk_power_mem k p e π ν r hx ha x c
  exact ⟨a, π.stalkMap_injective_of_isDominant x (ha'.trans hc)⟩

end Curves.PowerSpan
