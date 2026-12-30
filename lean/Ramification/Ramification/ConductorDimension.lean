/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorForm
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The colength bound and its equality case -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (length_quotient_pow_maximalIdeal)

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

theorem finite_thickening [FiniteDimensional k (ResidueField B)] (c : ℕ) :
    Module.Finite k (B ⧸ maximalIdeal B ^ c) := by
  have hn : length k (B ⧸ maximalIdeal B ^ c) ≠ ⊤ := by
    rw [IsLocalRing.length_restrictScalars k B, length_quotient_pow_maximalIdeal,
      ← length_eq_of_surjective (R := ResidueField k) residue_surjective, length_eq_finrank]
    rw [← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp (length_ne_top_iff.mp hn)).1
  infer_instance

theorem conductor_dimension [FiniteDimensional k (ResidueField B)] :
    finrank k (B ⧸ (maximalIdeal B ^ conductorOrder A).restrictScalars k) =
      finrank k (ResidueField B) * conductorOrder A := by
  change finrank k (B ⧸ maximalIdeal B ^ conductorOrder A) = _
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField k B,
    length_quotient_pow_maximalIdeal, ENat.toNat_natCast, mul_comm]

theorem map_colength {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (U : Submodule k M) (f : M →ₗ[k] N) (hf : LinearMap.ker f ≤ U)
    [FiniteDimensional k (M ⧸ LinearMap.ker f)] :
    finrank k (M ⧸ U) + finrank k (U.map f) = finrank k (M ⧸ LinearMap.ker f) := by
  let I := LinearMap.ker f
  let g := (LinearMap.range f).subtype.comp f.quotKerEquivRange.toLinearMap
  have hi : Function.Injective g :=
    (LinearMap.range f).injective_subtype.comp f.quotKerEquivRange.injective
  have e := ((U.map I.mkQ).equivMapOfInjective g hi).finrank_eq
  rw [← Submodule.map_comp, show g.comp I.mkQ = f from rfl] at e
  rw [← e, ← (Submodule.quotientQuotientEquivQuotient I U hf).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

namespace ConductorForm

variable {A} (l : ConductorForm A)

theorem map_le : A.toSubmodule.map l.mul ≤ A.toSubmodule.dualAnnihilator := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  exact fun y hy ↦ l.vanishes _ (A.mul_mem hx hy)

variable [FiniteDimensional k (ResidueField B)]

include l in
theorem map_dimension :
    finrank k (B ⧸ A.toSubmodule) + finrank k (A.toSubmodule.map l.mul) =
      finrank k (ResidueField B) * conductorOrder A := by
  have h : FiniteDimensional k (B ⧸ LinearMap.ker l.mul) := by
    rw [l.ker_mul]
    exact finite_thickening (k := k) (B := B) _
  rw [map_colength A.toSubmodule l.mul (by rw [l.ker_mul]; exact fun _ ↦ conductor_mem A),
    l.ker_mul, conductor_dimension]

end ConductorForm

end Ramification.Normalization
