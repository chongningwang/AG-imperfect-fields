/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Quotient
public import Curves.PerfectProduct
public import Curves.CompletedQuotient
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.Flat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Perfect product pairings on parameter quotients and completion -/

@[expose] public section
noncomputable section

open Module IsLocalRing AdicCompletion

namespace Curves

def PerfectParameter (k R : Type*) [Field k] [CommRing R] [Algebra k R] : Prop :=
  ∃ u : R, u ≠ 0 ∧ ¬ IsUnit u ∧ FiniteDimensional k (R ⧸ Ideal.span {u}) ∧
    PerfectProduct k (R ⧸ Ideal.span {u})

namespace PerfectParameter

variable {k R S : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem of_equiv {u : R} (hu : u ≠ 0) (hn : ¬ IsUnit u)
    (e : S ≃ₐ[k] (R ⧸ Ideal.span {u})) [FiniteDimensional k S] (h : PerfectProduct k S) :
    PerfectParameter k R :=
  ⟨u, hu, hn, Module.Finite.equiv e.toLinearEquiv, h.congr e⟩

theorem congr (h : PerfectParameter k R) (e : R ≃ₐ[k] S) : PerfectParameter k S := by
  obtain ⟨u, hu, hn, hf, hp⟩ := h
  apply of_equiv (u := e u) ((map_ne_zero_iff e e.injective).mpr hu)
    (fun he ↦ hn (by simpa using he.map e.symm))
    _ hp
  exact Ideal.quotientEquivAlg _ _ e (by rw [Ideal.map_span, Set.image_singleton]; rfl)

variable [IsLocalRing R] [IsNoetherianRing R]

local notation "T" => AdicCompletion (maximalIdeal R) R

theorem quotient_surjective (J : Ideal R) [IsArtinianRing (R ⧸ J)] :
    Function.Surjective (Ideal.quotientMap (J.map (algebraMap R T)) (algebraMap R T)
      (Ideal.le_comap_map (I := J))) := by
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_of_isArtinianRing_quotient J
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem_map_pow (IsNoetherian.noetherian (maximalIdeal R)) n x
  exact ⟨Ideal.Quotient.mk _ a, (Ideal.Quotient.eq.mpr (Ideal.map_mono hn ha)).symm⟩

def quotientEquiv (k : Type*) [Field k] [Algebra k R] (J : Ideal R) [IsArtinianRing (R ⧸ J)] :
    (R ⧸ J) ≃ₐ[k] (T ⧸ J.map (algebraMap R T)) :=
  AlgEquiv.ofBijective (Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom k R T)
    (show J ≤ (J.map (algebraMap R T)).comap (algebraMap R T) from Ideal.le_comap_map))
    ⟨Ideal.quotientMap_injective' (f := algebraMap R T) (J := J)
      (I := J.map (algebraMap R T)) (H := Ideal.le_comap_map)
      (le_of_eq (J.comap_map_eq_self_of_faithfullyFlat (B := T))), quotient_surjective J⟩

theorem completion (h : PerfectParameter k R) : PerfectParameter k T := by
  obtain ⟨u, hu, hn, hf, hp⟩ := h
  have : IsArtinianRing (R ⧸ Ideal.span {u}) := IsArtinianRing.of_finite k _
  have hi : Function.Injective (algebraMap R T) := of_injective (maximalIdeal R) R
  have he := quotientEquiv k (Ideal.span {u})
  rw [Ideal.map_span, Set.image_singleton] at he
  exact of_equiv (by exact (map_ne_zero_iff _ hi).mpr hu)
    (fun hh ↦ hn (isUnit_of_map_unit (algebraMap R T) u hh)) he hp

end PerfectParameter

end Curves
