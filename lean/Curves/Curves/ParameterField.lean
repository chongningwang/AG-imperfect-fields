/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.StalkPushout
public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.RingTheory.TensorProduct.Reduced

/-! # A rational parameter after a bounded change of constants -/

@[expose] public section
noncomputable section

open CategoryTheory IntermediateField Module
open scoped TensorProduct IntermediateField

namespace Curves.GenericLength

theorem field_of_powers {R S : Type*} [Field R] [CommRing S] [Nontrivial S] [IsReduced S]
    {q : ℕ} {f : R →+* S} (hq : 0 < q) (h : HasPowers q f) : IsField S := by
  refine ⟨exists_pair_ne S, mul_comm, fun {x} hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := h x
  have hn : a ≠ 0 := fun e ↦ hx (isNilpotent_iff_eq_zero.mp ⟨q, by rw [← ha, e, map_zero]⟩)
  have hu := (isUnit_pow_iff hq.ne').mp (ha ▸ (isUnit_iff_ne_zero.mpr hn).map f :
    IsUnit (x ^ q))
  exact hu.exists_right_inv

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K] {F : Type u} [Field F] [Algebra k F]
  {t : F} (ht : Transcendental k t) {p e : ℕ} [ExpChar k p]
  (hK : HasPowers (p ^ e) (algebraMap k K))

include ht in
theorem parameter_reduced : IsReduced (k⟮t⟯ ⊗[k] K) := by
  let a := Algebra.TensorProduct.congr (RatFunc.algEquivOfTranscendental t ht).symm
    (AlgEquiv.refl : K ≃ₐ[k] K)
  exact isReduced_of_injective a a.injective

include ht hK in
theorem parameter_field : IsField (k⟮t⟯ ⊗[k] K) := by
  have := parameter_reduced k K ht
  exact field_of_powers (pow_pos (expChar_pos k p) e)
    (HasPowers.pushout hK _ _ _ (CommRingCat.isPushout_tensorProduct k k⟮t⟯ K))

include ht in
theorem power_degree (q : ℕ) :
    finrank k⟮t ^ q⟯ F = q * finrank k⟮t⟯ F := by
  have h : k⟮t ^ q⟯ ≤ k⟮t⟯ := adjoin_simple_le_iff.mpr
    (pow_mem (mem_adjoin_simple_self k t) q)
  rw [← relfinrank_mul_finrank_top h, ht.relfinrank_adjoin_pow_adjoin]

theorem power_mem_parameter {p : ℕ} [ExpChar F p] (e : ℕ) (x : k⟮t⟯) :
    (x : F) ^ p ^ e ∈ k⟮t ^ p ^ e⟯ := by
  let D := k⟮t ^ p ^ e⟯
  refine adjoin_induction k (motive := fun y _ ↦ iterateFrobenius F p e y ∈ D)
    ?_ ?_ ?_ ?_ ?_ x.property
  · rintro _ rfl
    exact mem_adjoin_simple_self _ _
  · intro a
    exact pow_mem (D.algebraMap_mem a) _
  · intro _ _ _ _ h j
    rw [map_add]
    exact add_mem h j
  · intro _ _ h
    rw [map_inv₀]
    exact inv_mem h
  · intro _ _ _ _ h j
    rw [map_mul]
    exact mul_mem h j

end Curves.GenericLength
