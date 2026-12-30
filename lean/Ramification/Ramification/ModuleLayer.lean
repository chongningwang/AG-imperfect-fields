/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerTerm
public import Curves.NormalizedModule

/-! # Normalization loss of a finite module -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification.Normalization

variable {k B E : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] [AddCommGroup E] [Module B E] [Module k E] [IsScalarTower k B E]
  {A : Subalgebra k B} {q : ℕ}

namespace Layer

variable (G : Layer A E) (p : Parameter A q)

omit [IsDomain B] [IsDiscreteValuationRing B] [IsScalarTower k B E] in
theorem full (h : A = ⊤) : G.toSubmodule = ⊤ := by
  apply top_unique
  intro x hx₀
  clear hx₀
  have hx : x ∈ Submodule.span B (G.toSubmodule : Set E) := by rw [G.generates]; trivial
  induction hx using Submodule.span_induction with
  | mem _ hy => exact hy
  | zero => exact G.toSubmodule.zero_mem
  | add _ _ _ _ ha hb => exact G.toSubmodule.add_mem ha hb
  | smul a _ _ hy => exact G.stable a (by rw [h]; trivial) _ hy

variable [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] [Free B E] [Module.Finite B E] [Nontrivial E]

omit [IsScalarTower k B E] [Nontrivial E] in
theorem loss_of_full (h : A = ⊤) : G.loss p = 0 := by
  let _ := action (E := E) p
  obtain ⟨_, _, _, _⟩ := G.free_rank p
  let U := G.lattice p
  have hU : U = ⊤ := top_unique fun x _ ↦ show x ∈ G.toSubmodule by rw [G.full h]; trivial
  have : Subsingleton (E ⧸ LinearMap.range U.subtype) := by
    rw [Submodule.range_subtype, hU]
    infer_instance
  have := Free.of_subsingleton k⟦X⟧ (E ⧸ LinearMap.range U.subtype)
  funext x
  exact DVR.loss_eq_zero_of_free_coker U.subtype ((q : ℝ) * x)

theorem term_of_full (h : A = ⊤) : (G.term p).loss = 0 := by
  funext x
  change G.weighted p x = 0
  rw [weighted, G.loss_of_full p h, Pi.zero_apply, mul_zero]

end Layer

open Curves.NormalizedModule

variable (R M : Type*) [CommRing R] [Algebra R B] [AddCommGroup M] [Module R M]

def moduleLayer (A : Subalgebra k B) : Layer A (Hull R B M) where
  toSubmodule := sourceSpan A
  stable := stable A
  generates := span_source A

variable [Module.Finite R M] [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] (p : Parameter A q)

open Classical in
def moduleTerm : LayerTerm q :=
  haveI := finite R B M
  haveI := free R B M
  if _ : Nontrivial (Hull R B M) then (moduleLayer R M A).term p else LayerTerm.empty q

theorem moduleTerm_eq (p' : Parameter A q) : moduleTerm R M p = moduleTerm R M p' := by
  have := finite R B M
  have := free R B M
  unfold moduleTerm
  split
  · exact Layer.term_eq _ _ _
  · rfl

theorem moduleTerm_of_full (h : A = ⊤) : (moduleTerm R M p).loss = 0 := by
  have := finite R B M
  have := free R B M
  unfold moduleTerm
  split
  · exact Layer.term_of_full _ _ h
  · rfl

end Ramification.Normalization
