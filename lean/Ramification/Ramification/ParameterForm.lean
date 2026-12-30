/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorEquality
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Perfect product forms modulo a parameter -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (length_quotient_pow_maximalIdeal)

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

/-- A functional on the ambient ring whose restriction induces a perfect pairing on A/uA. -/
def ParameterForm (u : B) (f : Dual k B) : Prop :=
  (∀ a ∈ A, f (u * a) = 0) ∧
    ∀ x ∈ A, (∀ y ∈ A, f (x * y) = 0) → ∃ a ∈ A, x = u * a

namespace ConductorForm

variable {A} (l : ConductorForm A)

include l in
theorem nonzero_on_penultimate (hc : conductorOrder A ≠ 0) :
    ∃ z ∈ maximalIdeal B ^ (conductorOrder A - 1), l.form z ≠ 0 := by
  by_contra! h
  have hle : conductorOrder A ≤ conductorOrder A - 1 := by
    rw [conductorOrder_le]
    exact fun x hx ↦ conductor_mem A (l.detects _ fun y ↦ h _ (Ideal.mul_mem_right y _ hx))
  omega

include l in
theorem parameter_dvd (hc : conductorOrder A ≠ 0) {u x : B} {f : Dual k B}
    (hf : ∀ b, f (u * b) = l.form b) (hx : ∀ y ∈ A, f (x * y) = 0) : u ∣ x := by
  by_contra hn
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp
    (le_of_not_ge (mt IsDiscreteValuationRing.addVal_le_iff_dvd.mp hn))
  have hm : r ∈ maximalIdeal B := by
    intro h
    apply hn
    rw [hr]
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp h
    exact ⟨s, by rw [mul_assoc, hs, mul_one]⟩
  obtain ⟨z, hz, hnz⟩ := l.nonzero_on_penultimate hc
  have ha : r * z ∈ A := by
    apply conductor_mem A
    have h := Ideal.mul_mem_mul hm hz
    rwa [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ conductorOrder A)] at h
  apply hnz
  rw [← hf, hr, mul_assoc, hx _ ha]

include l in
theorem parameter_form [FiniteDimensional k (ResidueField B)]
    (he : finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule))
    (hc : conductorOrder A ≠ 0) {u : B} (hu : u ≠ 0) :
    ∃ f : Dual k B, ParameterForm A u f := by
  obtain ⟨f, hf⟩ := l.extend_mul hu
  refine ⟨f, fun a ha ↦ (hf a).trans (l.vanishes a ha), fun x _ hx ↦ ?_⟩
  obtain ⟨b, rfl⟩ := l.parameter_dvd hc hf hx
  refine ⟨b, (l.orthogonal_iff he b).mp ?_, rfl⟩
  intro a ha
  rw [← hf, mul_comm a, ← mul_assoc, hx a ha]

end ConductorForm

omit [FiniteDimensional k (B ⧸ A.toSubmodule)] in
theorem parameter_form_top (u : B) (hu : u ≠ 0) (hn : ¬ IsUnit u) :
    ∃ f : Dual k B, ParameterForm (⊤ : Subalgebra k B) u f := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hu ht
  have h : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at he
    exact hn (isUnit_of_dvd_one he.dvd)
  let U := (maximalIdeal B ^ n).restrictScalars k
  have hU (x : B) : x ∈ U ↔ u ∣ x := by
    change x ∈ maximalIdeal B ^ n ↔ _
    rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, he.dvd_iff_dvd_left]
  have hm : t ^ (n - 1) ∉ U := by
    rw [hU, he.dvd_iff_dvd_left, ← IsDiscreteValuationRing.addVal_le_iff_dvd,
      ht.addVal_pow, ht.addVal_pow]
    exact_mod_cast (by omega : ¬ n ≤ n - 1)
  obtain ⟨f, hf, hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm inferInstance
  refine ⟨f, fun a _ ↦ show f _ ∈ (⊥ : Submodule k k) by
    rw [← hv]; exact ⟨_, (hU _).mpr (dvd_mul_right u a), rfl⟩, fun x _ hx ↦ ?_⟩
  by_cases hd : u ∣ x
  · obtain ⟨a, ha⟩ := hd
    exact ⟨a, trivial, ha⟩
  have hz : x ≠ 0 := fun h ↦ hd (h ▸ dvd_zero _)
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hz ht
  have hmn : m < n := by
    by_contra! hle
    exact hd (he.dvd.trans ((pow_dvd_pow t hle).trans hm.symm.dvd))
  obtain ⟨a, ha⟩ := hm.dvd.trans (pow_dvd_pow t (show m ≤ n - 1 by omega))
  exact (hf (ha ▸ hx a trivial)).elim

theorem exists_parameter_form [FiniteDimensional k (ResidueField B)]
    (he : finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule))
    (u : B) (hu : u ≠ 0) (hn : ¬ IsUnit u) :
    ∃ f : Dual k B, ParameterForm A u f := by
  by_cases hc : conductorOrder A = 0
  · have ha : A = ⊤ := top_unique fun x _ ↦ conductor_mem A (by simp [hc])
    rw [ha]
    exact parameter_form_top u hu hn
  obtain ⟨l⟩ := conductorForm_exists A
  exact l.parameter_form he hc hu

end Ramification.Normalization
