/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpColumns
public import Curves.DVRBasis

/-! # Column divisibility of the Dedekind embedding -/

@[expose] public section
noncomputable section

open Polynomial

open Module IsLocalRing
open IsDiscreteValuationRing hiding maximalIdeal
open scoped TensorProduct

namespace Ramification.Dedekind

variable {O S R ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra O S] [IsLocalHom (algebraMap O S)] [FaithfulSMul O S]
  [Algebra O R] [IsLocalHom (algebraMap O R)] [FaithfulSMul O R]
  {r : ℕ} {z : S} {t : R}

theorem enat_index_cancel {m : ℕ} (hm : 0 < m) (x : ℕ∞)
    (h : (m * r : ℕ) = m • x) : x = ↑r := by
  cases x using ENat.recTopCoe with
  | top =>
    rw [nsmul_eq_mul, ENat.mul_top (by exact_mod_cast hm.ne')] at h
    exact (ENat.natCast_ne_top _ h).elim
  | coe x =>
    rw [nsmul_eq_mul] at h
    have he : m * r = m * x := by exact_mod_cast h
    exact congrArg Nat.cast (Nat.eq_of_mul_eq_mul_left hm he).symm

theorem uniformizer_order (σ : S →ₐ[O] R) (hz : Irreducible z)
    (hm : 0 < (maximalIdeal S).ramificationIdx O)
    (he : (maximalIdeal R).ramificationIdx O = (maximalIdeal S).ramificationIdx O * r) :
    addVal R (σ z) = r := by
  obtain ⟨π, hπ⟩ := exists_irreducible O
  have hn := (map_ne_zero_iff (algebraMap O S) (FaithfulSMul.algebraMap_injective O S)).mpr
    hπ.ne_zero
  obtain ⟨u, hu⟩ := TauCeti.IsDiscreteValuationRing.exists_unit_mul_pow_ramificationIdx hπ hn hz
  have h := congrArg (fun x ↦ addVal R (σ x)) hu
  change addVal R (σ (algebraMap O S π)) = addVal R (σ _) at h
  rw [σ.commutes, TauCeti.IsDiscreteValuationRing.addVal_algebraMap,
    addVal_uniformizer hπ, he, nsmul_eq_mul, mul_one, map_mul, map_pow, addVal_mul,
    addVal_eq_zero_iff.mpr (u.isUnit.map σ), zero_add, addVal_pow] at h
  exact enat_index_cancel hm _ h

theorem uniformizer_dvd (σ : S →ₐ[O] R) (hz : Irreducible z) (ht : Irreducible t)
    (hm : 0 < (maximalIdeal S).ramificationIdx O)
    (he : (maximalIdeal R).ramificationIdx O = (maximalIdeal S).ramificationIdx O * r)
    (i : ℕ) (v : S) : t ^ (i * r) ∣ σ (z ^ i * v) := by
  rw [map_mul, map_pow, mul_comm i r, pow_mul]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow_of_dvd
  rw [← addVal_le_iff_dvd, ht.addVal_pow, uniformizer_order σ hz hm he]

theorem column_divides (σ : ι → S →ₐ[O] R) (hz : Irreducible z) (ht : Irreducible t)
    (hm : 0 < (maximalIdeal S).ramificationIdx O)
    (he : (maximalIdeal R).ramificationIdx O = (maximalIdeal S).ramificationIdx O * r)
    (i : ℕ) (v : S) :
    ∃ w : ι → R, embedding σ (1 ⊗ₜ[O] (z ^ i * v)) = t ^ (i * r) • w := by
  choose w hw using fun j ↦ uniformizer_dvd (σ j) hz ht hm he i v
  exact ⟨w, funext fun j ↦ by rw [embedding_tmul, one_mul, hw]; rfl⟩

theorem residue_basis (O S : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra O S] [IsLocalHom (algebraMap O S)] [FaithfulSMul O S]
    [Module.Finite O S] [Module.Free O S] {z : S} (hz : Irreducible z) :
    let m := (maximalIdeal S).ramificationIdx O
    let n := finrank (ResidueField O) (ResidueField S)
    ∃ (v : Fin n → S) (b : Basis (Fin m × Fin n) O S), ∀ j, b j = z ^ j.1.val * v j.2 := by
  have h := TauCeti.IsDiscreteValuationRing.map_maximalIdeal_eq_pow_ramificationIdx
    (Ideal.map_ne_bot_of_ne_bot (S := S) (not_a_field O))
  apply Curves.DVRBasis.basis hz h (finBasis (ResidueField O) (ResidueField S))
  rw [Fintype.card_fin, local_degree]

end Ramification.Dedekind
