/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourTable

/-! # Detecting monomial cusps in the square image -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module IsLocalRing
open Curves Curves.Cover Curves.Modification Ramification.Curve

universe u

namespace Ramification.Five

variable {k : Type u} [Field k]

open PowerSeries Normalization

theorem squares {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra k B] [CharP B 2] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]
    (hd : finrank k (ResidueField B) = 1) {u : B} (hu : Irreducible u) (hm : u ^ 2 ∈ A) :
    ∀ b : B, b ^ 2 ∈ A := by
  obtain ⟨n, hn⟩ := exists_conductor A hu
  suffices ∀ i : ℕ, (∀ b : B, (u ^ 2) ^ i * b ^ 2 ∈ A) → ∀ b : B, b ^ 2 ∈ A by
    apply this n
    intro b
    rw [pow_right_comm, sq, mul_assoc]
    exact hn _
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    apply ih
    intro b
    obtain ⟨c, hc⟩ := residue_constant hd b
    rw [hu.maximalIdeal_eq, Ideal.mem_span_singleton] at hc
    obtain ⟨v, hv⟩ := hc
    rw [sub_eq_iff_eq_add.mp hv, add_pow_char, mul_pow, mul_add, ← mul_assoc, ← pow_succ]
    exact A.add_mem (h v) (A.mul_mem (pow_mem hm _) (pow_mem (A.algebraMap_mem _) _))

variable {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (w : closedPoints V)

omit [IsRegular V] [IsFinite ν] [IsModification ν] in
theorem dense_le (C : Subalgebra k (completedStalk w.val))
    [IsDomain (completedStalk w.val)] [IsDiscreteValuationRing (completedStalk w.val)]
    [FiniteDimensional k (completedStalk w.val ⧸ C.toSubmodule)]
    (h : ∀ b ∈ (stalkAlg k ν w.val).range,
      algebraMap _ (completedStalk w.val) b ∈ C) : completedBase ν k w.val ≤ C := by
  have := Scheme.IsCurveOver.isNoetherian k W
  have := Scheme.IsCurveOver.isNoetherian k V
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible (completedStalk w.val)
  obtain ⟨n, hn⟩ := exists_conductor C hu
  rw [completedBase_eq_range]
  rintro _ ⟨b, rfl⟩
  let R := W.presheaf.stalk (ν w.val)
  let B := V.presheaf.stalk w.val
  obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (maximalIdeal R).fg_of_isNoetherianRing n b
  let g := (algebraMap B (completedStalk w.val)).comp (stalkAlg k ν w.val).toRingHom
  have hg : (completedPull k ν w.val).toRingHom.comp (algebraMap R _) = g := by
    ext1 x
    exact AdicCompletion.mapₐ_of (stalkAlg k ν w.val) (stalk_le k ν w.val) x
  have hm : (maximalIdeal R).map g ≤ maximalIdeal (completedStalk w.val) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact (Ideal.map_map _ _).symm.le.trans (Ideal.map_mono
      (Ideal.map_le_iff_le_comap.mpr (stalk_le k ν w.val)))
  have hd := Ideal.mem_map_of_mem (completedPull k ν w.val).toRingHom ha
  rw [Ideal.map_map, hg, Ideal.map_pow] at hd
  have he := Ideal.pow_right_mono hm n hd
  rw [hu.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    map_sub, ← RingHom.comp_apply, hg] at he
  obtain ⟨v, hv⟩ := he
  rw [sub_eq_iff_eq_add.mp hv]
  exact C.add_mem (hn v) (h _ ⟨a, rfl⟩)

variable [CharP k 2] {F E : Type u} [Field F] [Field E] [Algebra F E] [CharP E 2]

omit [CharP k 2] in
theorem square_le {B : Type u} [CommRing B] [Algebra k B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra B F] [IsFractionRing B F]
    {A C : Subalgebra k B} (hi : PowerImage F E 2 A) {y : E} {c : B}
    (hy : y ^ 2 = algebraMap F E (algebraMap B F c))
    (hg : IntermediateField.adjoin F {y} = ⊤)
    (hn : ∀ d : ResidueField B, d ^ 2 + residue B c ≠ 0)
    (hs : ∀ x : B, x ^ 2 ∈ C) (hc : c ∈ C) : A ≤ C := by
  apply (hi C).mpr
  intro b ξ he
  obtain ⟨r, s, hξ⟩ := quadratic_span (c := algebraMap B F c) (d := 0)
    (by rw [map_zero, zero_mul, add_zero, hy]) hg ξ
  rw [hξ, add_pow_char, mul_pow, hy, ← map_pow, ← map_pow, ← map_mul, ← map_add] at he
  obtain ⟨u, v, rfl⟩ := integral_coefficients hn ((algebraMap F E).injective he)
  exact C.add_mem (hs _) (C.mul_mem (hs _) hc)

theorem marked_delta (hi : Function.Injective ν) (hr : finrank k (V.residueField w.val) = 1)
    {u : V.presheaf.stalk w.val} (hu : Irreducible u)
    {e : ℕ} (he : 0 < e)
    (hp : u ^ 2 ∈ (stalkAlg k ν w.val).range)
    (hs : u ^ (2 ^ e + 1) ∈ (stalkAlg k ν w.val).range)
    (hle : ∀ C : Subalgebra k (V.presheaf.stalk w.val),
      (∀ x, x ^ 2 ∈ C) → u ^ (2 ^ e + 1) ∈ C → (stalkAlg k ν w.val).range ≤ C) :
    2 * completedDelta ν k w.val = 2 ^ e := by
  have := closedPoint_dvr k w
  have := (completed_spec ν k w.val (fun _ h ↦ hi h)).1
  have hr' := completed_residue k w hr
  have := Module.finite_of_finrank_pos (hr'.symm ▸ one_pos : 0 < finrank k
    (ResidueField (completedStalk w.val)))
  let f := IsScalarTower.toAlgHom k (V.presheaf.stalk w.val) (completedStalk w.val)
  have ht : Irreducible (f u) := completed_uniformizer hu
  have hq : 0 < 2 ^ e := by positivity
  obtain ⟨v, hv⟩ := exists_parameter k (show f u ^ 2 ^ e ∈ maximalIdeal _ from
    Ideal.pow_mem_of_mem _ ht.not_isUnit _ hq)
  let _ := v.toRingHom.toAlgebra
  have : IsScalarTower k k⟦X⟧ (completedStalk w.val) :=
    .of_algebraMap_eq fun a ↦ (v.commutes a).symm
  have ht' : algebraMap k⟦X⟧ (completedStalk w.val) X = f u ^ 2 ^ e := hv
  have := Cusp.finite_algebra k ht ht' hr' (dvd_pow_self 2 he.ne') hq
  let C := Cusp.algebra k (f u) 2 (2 ^ e)
  have h2 : f u ^ 2 ∈ C := Algebra.subset_adjoin (by simp)
  have h3 : f u ^ (2 ^ e + 1) ∈ C := Algebra.subset_adjoin (by simp)
  have := charP_of_injective_algebraMap (algebraMap k (completedStalk w.val)).injective 2
  have hh : (stalkAlg k ν w.val).range ≤ C.comap f :=
    hle _ (fun x ↦ by change f (x ^ 2) ∈ C; rw [map_pow]; exact squares C hr' ht h2 _)
      (by change f _ ∈ C; rw [map_pow]; exact h3)
  have hl := dense_le ν w C (fun b hb ↦ hh hb)
  have hd := Cusp.parameter_delta ht hr' he ht'
  have hsub : C ≤ completedBase ν k w.val := by
    intro b hb
    change b ∈ Algebra.adjoin k⟦X⟧ {f u ^ 2, f u ^ (2 ^ e + 1)} at hb
    have h₂ : f u ^ 2 ∈ completedBase ν k w.val := completed_power k ν _ hp
    induction hb using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with rfl | h
      · exact h₂
      · exact Set.singleton_subset_iff.mpr (completed_power k ν _ hs) h
    | algebraMap a =>
      obtain ⟨d, hd'⟩ := dvd_pow_self 2 he.ne'
      exact parameter_mem _ ht hq (by rw [hd', pow_mul]; exact pow_mem h₂ _) v hv a
    | add _ _ _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul _ _ _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  rw [completedDelta, le_antisymm hl hsub]
  exact hd.trans (mul_one _)

end Ramification.Five
