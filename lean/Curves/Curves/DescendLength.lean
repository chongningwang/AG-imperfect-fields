/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.DescendCoefficients

/-! # Exact dimension of the descended normalization quotient -/

@[expose] public section
noncomputable section

open Module IsLocalRing

universe u

namespace Curves.TateLocal

variable {k K D B : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing D] [CommRing B] [Algebra k D] [Algebra D B] [Algebra K B] [Algebra k B]
  [IsScalarTower k D B] [IsScalarTower k K B] [IsDomain B]
  (t : TensorEmbedding k K D B) (E : IntermediateField k K)
  {ι : Type*} [Fintype ι] {v : ι → B}
  (hv : ∀ i, v i ∈ saturation (order D B E))
  (hi : ∀ c : ι → K, ∑ i, c i • v i ∈ order D B (⊤ : IntermediateField k K) → c = 0)
  (hs : ∀ z : B, ∃ c : ι → K, z - ∑ i, c i • v i ∈ order D B (⊤ : IntermediateField k K))

include hi in
theorem coefficientMap_injective : Function.Injective (coefficientMap E hv) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  rw [coefficientMap_apply, Submodule.Quotient.mk_eq_zero] at hc
  have h := hi (fun i ↦ (c i : K)) (order_mono D B (show E ≤ ⊤ from le_top) hc)
  exact funext fun i ↦ Subtype.ext (congrFun h i)

variable [FaithfulSMul D B]
  (hd : ∃ a : D, a ≠ 0 ∧ ∀ z ∈ saturation (order D B E), a • z ∈ order D B E)

include t hd hs in
theorem coefficientMap_surjective : Function.Surjective (coefficientMap E hv) := by
  intro w
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨c, hc⟩ := hs z
  obtain ⟨d, he⟩ := descend_sum t E hd hv z.property c hc
  refine ⟨d, ?_⟩
  rw [coefficientMap_apply, eq_comm, Submodule.Quotient.eq]
  exact he

include t hd hs hi hv in
theorem descended_finrank [FiniteDimensional k E] :
    finrank k (saturation (order D B E) ⧸ (inside (order D B E)).toSubmodule) =
      Fintype.card ι * finrank k E := by
  let e := LinearEquiv.ofBijective (coefficientMap E hv)
    ⟨coefficientMap_injective E hv hi, coefficientMap_surjective t E hv hs hd⟩
  rw [← e.finrank_eq, finrank_pi_fintype]
  simp

include t hd hs hi hv in
theorem descended_length [FiniteDimensional k E] [IsLocalRing D] :
    (defect (order D B E)).toNat * finrank k (ResidueField D) =
      Fintype.card ι * finrank k E := by
  rw [← descended_finrank t E hv hi hs hd]
  exact (TauCeti.finrank_eq_length_mul_finrank_residueField k D _).symm

theorem cancel_residue_degree {p a s m n r e : ℕ} (hp : p.Prime)
    (ha : 0 < a) (he : m * (a * p ^ r) = n * (a * p ^ s) * p ^ e)
    (hd : p - 1 ∣ 2 * m) : p - 1 ∣ 2 * n := by
  have h : m * p ^ r = n * p ^ s * p ^ e := by
    apply Nat.eq_of_mul_eq_mul_left ha
    linear_combination (norm := ring) he
  have hp' := ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).symm
  apply ((hp'.pow_right s).mul_right (hp'.pow_right e)).dvd_of_dvd_mul_right
  rw [mul_assoc, ← mul_assoc n, ← h, ← mul_assoc]
  exact dvd_mul_of_dvd_left hd _

end Curves.TateLocal
