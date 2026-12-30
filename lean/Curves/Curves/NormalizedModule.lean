/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.CompletedDelta
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Pulling a finite module to a DVR and removing torsion -/

@[expose] public section
noncomputable section

open Module
open scoped TensorProduct

namespace Curves.NormalizedModule

variable (R B M : Type*) [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M]

abbrev Hull := (B ⊗[R] M) ⧸ Submodule.torsion B (B ⊗[R] M)

def image (m : M) : Hull R B M :=
  (Submodule.torsion B (B ⊗[R] M)).mkQ (1 ⊗ₜ[R] m)

theorem generates : Submodule.span B (Set.range (image R B M)) = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  let f := (Submodule.torsion B (B ⊗[R] M)).mkQ
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective (Submodule.torsion B (B ⊗[R] M)) z
  change f t ∈ _
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add]; exact Submodule.add_mem _ ht hs
  | tmul b m =>
    rw [← mul_one b, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

theorem finite [Module.Finite R M] : Module.Finite B (Hull R B M) := by
  unfold Hull
  infer_instance

theorem free [IsDomain B] [IsDiscreteValuationRing B] [Module.Finite R M] :
    Free B (Hull R B M) := by
  have := finite R B M
  exact Module.free_of_finite_type_torsion_free'

variable {R B M} {k : Type*} [Field k] [Algebra k B]

def sourceSpan (A : Subalgebra k B) : Submodule k (Hull R B M) :=
  (Submodule.span A (Set.range (image R B M))).restrictScalars k

theorem stable (A : Subalgebra k B) (a : B) (ha : a ∈ A)
    (x : Hull R B M) (hx : x ∈ sourceSpan A) : a • x ∈ sourceSpan A :=
  (Submodule.span A (Set.range (image R B M))).smul_mem (⟨a, ha⟩ : A) hx

theorem span_source (A : Subalgebra k B) :
    Submodule.span B (sourceSpan (R := R) (M := M) A : Set (Hull R B M)) = ⊤ := by
  apply top_unique
  rw [← generates R B M]
  exact Submodule.span_mono fun _ hx ↦ Submodule.subset_span (R := A) hx

end Curves.NormalizedModule
