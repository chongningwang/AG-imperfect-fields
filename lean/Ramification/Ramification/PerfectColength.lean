/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ChangeParameter
public import Curves.PerfectParameter

/-! # Conductor colength from a perfect parameter quotient -/

@[expose] public section
noncomputable section

open Module IsLocalRing

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] {A : Subalgebra k B}

theorem form_of_perfect {u : A}
    (h : Curves.PerfectProduct k (A ⧸ Ideal.span {u})) :
    ∃ f, ParameterForm A u f := by
  obtain ⟨e, he⟩ := h
  let π := Ideal.Quotient.mkₐ k (Ideal.span {u})
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective A.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let f := (e 1).comp (π.toLinearMap.comp l)
  have hf (a : A) : f a = e 1 (π a) := congrArg (fun z ↦ e 1 (π z)) (LinearMap.congr_fun hl a)
  refine ⟨f, fun a ha ↦ ?_, fun x hx hxy ↦ ?_⟩
  · rw [show (u : B) * a = ↑(u * (⟨a, ha⟩ : A)) from rfl, hf, map_mul,
      show π u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
      zero_mul, map_zero]
  · let z : A := ⟨x, hx⟩
    have hz : π z = 0 := by
      apply e.injective
      rw [map_zero]
      apply LinearMap.ext
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      change e (π z) (π a) = 0
      rw [he, ← map_mul, ← hf]
      exact hxy a a.property
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    exact ⟨a, a.property, congrArg (fun b : A ↦ (b : B)) ha⟩

variable [IsDomain B] [IsDiscreteValuationRing B] [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)]

theorem colength_of_perfectParameter [IsLocalHom (algebraMap A B)]
    (h : Curves.PerfectParameter k A) :
    finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule) := by
  obtain ⟨u, hu, hn, _, hp⟩ := h
  obtain ⟨f, hf⟩ := form_of_perfect hp
  exact hf.colength (fun h ↦ hu (Subtype.ext h)) u.property
    (fun h ↦ hn (isUnit_of_map_unit (algebraMap A B) u h))

end Ramification.Normalization
