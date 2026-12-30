/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerSpan

/-! # Independent classes modulo spans of powers -/

@[expose] public section
noncomputable section

open Module

namespace Curves.PowerSpan

variable {k C ι : Type*} [Field k] [CommRing C] [Algebra k C] [Finite ι]
  {q r : ℕ} {v : ι → C}

def Independent (k : Type*) [Field k] [Algebra k C] (q : ℕ) (v : ι → C) :=
  LinearIndependent k (fun i ↦ (powers k q C).mkQ (v i))

omit [Finite ι] in
theorem independent_iff [Fintype ι] :
    Independent k q v ↔ ∀ a : ι → k, ∑ i, a i • v i ∈ powers k q C → ∀ i, a i = 0 := by
  unfold Independent
  rw [Fintype.linearIndependent_iff]
  simp only [← map_smul, ← map_sum]
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem Independent.dual [DecidableEq ι] (h : Independent k q v) (i : ι) :
    ∃ f : C →ₗ[k] C, (∀ x, f (x ^ q) = 0) ∧ ∀ j, f (v j) = if j = i then 1 else 0 := by
  let _ := Fintype.ofFinite ι
  let s := (powers k q C).mkQ
  obtain ⟨t, ht⟩ := (Fintype.linearCombination k (fun j ↦ s (v j))).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp h))
  refine ⟨(Algebra.linearMap k C).comp ((LinearMap.proj i).comp (t.comp s)), ?_, ?_⟩
  · intro x
    have hx : s (x ^ q) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr (pow_mem k q x)
    simp [hx]
  · intro j
    have he : t (s (v j)) = Pi.single j 1 := by
      simpa only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] using LinearMap.congr_fun ht (Pi.single j 1)
    simp [he, Pi.single_apply, eq_comm]

theorem Independent.pow [Nontrivial C] (h : Independent k q v) (hr : 0 < r)
    (hl : Lifts k r C) : Independent k (q * r) (fun i ↦ v i ^ r) := by
  classical
  let _ := Fintype.ofFinite ι
  apply independent_iff.mpr
  intro a ha i
  obtain ⟨f, hf, hv⟩ := h.dual i
  obtain ⟨g, hg⟩ := hl f
  have he := LinearMap.mem_ker.mp (lift_mem hg hf hr ha)
  simp only [map_sum, map_smul, hg, hv, ite_pow, one_pow, zero_pow hr.ne', smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  exact (smul_eq_zero.mp he).resolve_right one_ne_zero

variable {B : Type*} [CommRing B] [Algebra k B]

def defect (k : Type*) [Field k] [Algebra k B] [Algebra k C] (q : ℕ) (f : B →ₐ[k] C) :=
  (powers k q C).comap f.toLinearMap

variable (k) (q) (f : B →ₐ[k] C)

theorem independent_map (b : ι → B) :
    Independent k q (fun i ↦ f (b i)) ↔
      LinearIndependent k (fun i ↦ (defect k q f).mkQ (b i)) := by
  let _ := Fintype.ofFinite ι
  rw [independent_iff, Fintype.linearIndependent_iff]
  simp only [← map_smul, ← map_sum]
  apply forall_congr'
  intro a
  exact imp_congr (Submodule.Quotient.mk_eq_zero (defect k q f)).symm Iff.rfl

theorem classes [FiniteDimensional k (B ⧸ defect k q f)] :
    ∃ b : Fin (finrank k (B ⧸ defect k q f)) → B, Independent k q (fun i ↦ f (b i)) := by
  let w := finBasis k (B ⧸ defect k q f)
  choose b hb using fun i ↦ (defect k q f).mkQ_surjective (w i)
  exact ⟨b, (independent_map k q f b).mpr (by simp_rw [hb]; exact w.linearIndependent)⟩

end Curves.PowerSpan
