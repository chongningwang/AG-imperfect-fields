/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Duality in the equality case of the conductor bound -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (length_quotient_pow_maximalIdeal)

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

omit [IsDomain B] [IsDiscreteValuationRing B] [FiniteDimensional k (B ⧸ A.toSubmodule)] in
theorem dual_colength :
    finrank k A.toSubmodule.dualAnnihilator = finrank k (B ⧸ A.toSubmodule) := by
  rw [← A.toSubmodule.dualQuotEquivDualAnnihilator.finrank_eq, Subspace.dual_finrank_eq]

variable [FiniteDimensional k (ResidueField B)]

theorem conductor_bound :
    finrank k (ResidueField B) * conductorOrder A ≤ 2 * finrank k (B ⧸ A.toSubmodule) := by
  obtain ⟨l⟩ := conductorForm_exists A
  have := Module.Finite.equiv A.toSubmodule.dualQuotEquivDualAnnihilator
  rw [← l.map_dimension, two_mul]
  exact Nat.add_le_add_left ((Submodule.finrank_mono l.map_le).trans_eq (dual_colength A)) _

namespace ConductorForm

variable {A} (l : ConductorForm A)

theorem map_eq_iff :
    A.toSubmodule.map l.mul = A.toSubmodule.dualAnnihilator ↔
      finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule) := by
  have := Module.Finite.equiv A.toSubmodule.dualQuotEquivDualAnnihilator
  rw [← l.map_dimension, two_mul, Nat.add_left_cancel_iff, ← dual_colength A]
  exact ⟨fun h ↦ by rw [h], Submodule.eq_of_le_of_finrank_eq l.map_le⟩

theorem orthogonal_iff (he : finrank k (ResidueField B) * conductorOrder A =
    2 * finrank k (B ⧸ A.toSubmodule)) (b : B) :
    (∀ a ∈ A, l.form (a * b) = 0) ↔ b ∈ A := by
  refine ⟨fun h ↦ ?_, fun hb a ha ↦ l.vanishes _ (A.mul_mem ha hb)⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A.toSubmodule b).mp
  rw [← l.map_eq_iff.mpr he]
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

omit [FiniteDimensional k (ResidueField B)] in
theorem extend_mul {u : B} (hu : u ≠ 0) :
    ∃ f : Dual k B, ∀ b : B, f (u * b) = l.form b := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.mulLeft k u) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hu))
  exact ⟨l.form.comp g, fun b ↦ congrArg l.form (LinearMap.congr_fun hg b)⟩

end ConductorForm

end Ramification.Normalization
