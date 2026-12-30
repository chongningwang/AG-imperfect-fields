/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerOrder

/-! # Comparing two successive orders inside their saturations -/

@[expose] public section
noncomputable section

open Module

namespace Curves.TateLocal

variable {D B : Type*} [CommRing D] [CommRing B] [Algebra D B] [IsDomain B]
  {S T : Subalgebra D B} {p : ℕ} {y : B}

theorem saturation_mono (h : S ≤ T) : saturation S ≤ saturation T := by
  rintro z ⟨a, ha, hn, he⟩
  exact ⟨a, h ha, hn, h he⟩

def inside (S : Subalgebra D B) : Subalgebra D (saturation S) :=
  S.comap (saturation S).val

def defect (S : Subalgebra D B) := length D (saturation S ⧸ (inside S).toSubmodule)

theorem inside_denominator [FaithfulSMul D B] (S : Subalgebra D B)
    (h : ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation S, a • z ∈ S) :
    ∃ a : saturation S, a ≠ 0 ∧ ∀ z : saturation S, a * z ∈ inside S := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨algebraMap D _ a, ?_, fun z ↦ by rw [← Algebra.smul_def]; exact he z z.property⟩
  exact fun e ↦ ha ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective D B)).mp
    (congrArg Subtype.val e))

namespace PowerStep

variable (h : PowerStep S T p y)
  [Algebra (saturation S) (saturation T)]
  (hab : ∀ a : saturation S, (algebraMap (saturation S) (saturation T) a : B) = a)
  {u : saturation T} (hu : (u : B) = y)

include hab hu in
theorem eval_sum (c : Fin p → inside S) :
    ((∑ i, c i • u ^ i.val : saturation T) : B) =
      ∑ i, ((c i).val : B) * y ^ i.val := by
  change (saturation T).val _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((c i).val • u ^ i.val : saturation T).val = _
  rw [Algebra.smul_def]
  rw [Subalgebra.coe_mul, hab, Subalgebra.coe_pow, hu]

include h hab hu in
theorem inside_independent : LinearIndependent (inside S) (fun i : Fin p ↦ u ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let d : Fin p → S := fun j ↦ ⟨(c j).val, (c j).property⟩
  have he : ∑ j, d j • y ^ j.val = 0 :=
    (eval_sum hab hu c).symm.trans (congrArg Subtype.val hc)
  exact Subtype.ext (Subtype.ext (congrArg (fun z : S ↦ (z : B))
    (Fintype.linearIndependent_iff.mp h.independent d he i)))

include h hab hu in
theorem inside_power : ∃ a : inside S, algebraMap (inside S) (saturation T) a = u ^ p := by
  refine ⟨⟨⟨_, le_saturation S h.power⟩, h.power⟩, Subtype.ext ?_⟩
  exact (hab _).trans (by rw [Subalgebra.coe_pow, hu]; rfl)

include h hab hu in
theorem inside_adjoin [Fact p.Prime] [IsScalarTower D (saturation S) (saturation T)] :
    inside T = (Algebra.adjoin (inside S) {u}).restrictScalars D := by
  ext z
  change (z : B) ∈ T ↔ z ∈ (Algebra.adjoin (inside S) {u}).toSubmodule
  rw [h.coeffs, ← span_powers_eq (h.inside_power hab hu),
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc, he⟩
    let d : Fin p → inside S := fun i ↦ ⟨⟨_, le_saturation S (hc i)⟩, hc i⟩
    exact ⟨d, Subtype.ext ((eval_sum hab hu d).trans he)⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i).val, fun i ↦ (c i).property,
      (eval_sum hab hu c).symm.trans (congrArg Subtype.val hc)⟩

end PowerStep

end Curves.TateLocal
