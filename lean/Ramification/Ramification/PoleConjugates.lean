/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.PoleDegree
public import Ramification.Intrinsic

/-! # Artin–Schreier conjugates in the ring of integers -/

@[expose] public section
noncomputable section

open IsDiscreteValuationRing hiding maximalIdeal
open IsLocalRing Module

namespace Ramification.ArtinSchreier

section

variable {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R]
  {p n : ℕ} [Fact p.Prime] {a : O} {x : R}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsDomain R] [IsDiscreteValuationRing R]
  [Fact p.Prime] in
theorem InverseRoot.map (hx : InverseRoot p (algebraMap O R a) x) (σ : R →ₐ[O] R) :
    InverseRoot p (algebraMap O R a) (σ x) := by
  unfold InverseRoot at *
  simpa only [map_pow, map_mul, map_sub, map_one, AlgHom.commutes] using congrArg σ hx

omit [IsDomain O] [IsDiscreteValuationRing O] [IsDiscreteValuationRing R] in
theorem conjugate_ne {s T : R} {b : ℕ} (ht : T ≠ 0) (hs : x ^ b = T * s)
    (hg : Algebra.adjoin O {s} = ⊤) {σ τ : R →ₐ[O] R} (hσ : σ T = T) (hτ : τ T = T)
    (hne : σ ≠ τ) : σ x ≠ τ x := by
  intro he
  apply hne
  apply AlgHom.ext_of_adjoin_eq_top hg
  rintro _ rfl
  have h := congrArg σ hs
  have k := congrArg τ hs
  rw [map_pow, map_mul, hσ, he] at h
  rw [map_pow, map_mul, hτ] at k
  exact mul_left_cancel₀ ht (h.symm.trans k)

variable [IsLocalHom (algebraMap O R)] [Module.Finite O R] [Free O R] [CharP R p]
  (ha : addVal O a = n) (hn : ¬ p ∣ n) (hx : InverseRoot p (algebraMap O R a) x)
  (hd : finrank O R ≤ p)

include ha hn hx hd

theorem pole_conjugates :
    ∃ s : R, Algebra.adjoin O {s} = ⊤ ∧
      ∀ σ τ : R →ₐ[O] R, σ ≠ τ → addVal R (σ s - τ s) = ↑(n + 1) := by
  obtain ⟨T, ht⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨b, c, he, hb⟩ := inverse_exponent hn
  obtain ⟨s, hs, hg⟩ := pole_parameter ha hn hx hd ht he
  have hT : addVal R (algebraMap O R T) = p := by
    rw [TauCeti.IsDiscreteValuationRing.addVal_algebraMap, addVal_uniformizer ht,
      (pole_degree ha hn hx hd).1, nsmul_eq_mul, mul_one]
  have ht0 : algebraMap O R T ≠ 0 := mt addVal_eq_top_iff.mpr
    (hT ▸ ENat.natCast_ne_top p)
  have hσ (σ : R →ₐ[O] R) : σ (algebraMap O R T ^ c) = algebraMap O R T ^ c := by
    rw [map_pow, AlgHom.commutes]
  have hmap (σ : R →ₐ[O] R) : σ x ^ b = algebraMap O R T ^ c * σ s := by
    rw [← map_pow, hs, map_mul, hσ]
  refine ⟨s, hg, fun σ τ h ↦ ?_⟩
  exact parameter_distance hT (Nat.pos_of_ne_zero (fun h ↦ hn (h ▸ dvd_zero _)))
    (pole_order ha hn hx hd) (hx.map σ) (hx.map τ)
    (conjugate_ne (pow_ne_zero c ht0) hs hg (hσ σ) (hσ τ) h) he hb (hmap σ) (hmap τ)

end

open Dedekind

universe u

variable (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [Algebra O F] [IsFractionRing O F]
  [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E] [IsGalois F E]

theorem self_index :
    letI := integralClosure_dvr O F E
    relativeIndex O F E E = 1 := by
  let := integralClosure_dvr O F E
  have he := ramificationIdx_eq_mul_relativeIndex O F E E
  exact Nat.eq_of_mul_eq_mul_left (Ideal.ramificationIdx_pos O
    (maximalIdeal (integralClosure O E))) (by rw [mul_one]; exact he.symm)

theorem inverse_loss {p n : ℕ} [Fact p.Prime] [CharP O p] {a : O}
    (ha : addVal O a = n) (hn : ¬ p ∣ n) {x : integralClosure O E}
    (hx : InverseRoot p (algebraMap O (integralClosure O E) a) x)
    (hd : finrank F E ≤ p) (t : ℝ) :
    Real.exp (-separableLoss O F E t) = EvenSigns.geometric p (↑(n + 1) * t) / p := by
  let := integralClosure_dvr O F E
  have := IsIntegralClosure.finite O F E (integralClosure O E)
  have : IsTorsionFree O E := IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E (integralClosure O E)
  have : CharP (integralClosure O E) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast (algebraMap O _), CharP.cast_eq_zero O p, map_zero])
  have hr := IsIntegralClosure.rank O F E (integralClosure O E)
  have hb := hr.le.trans hd
  obtain ⟨s, hs, hv⟩ := pole_conjugates ha hn hx hb
  have he := rank_factorization O F E E hs
  have hv' (i j : E →ₐ[F] E) (h : i ≠ j) :=
    hv _ _ ((integralEmbeddings_injective O F E E).ne h)
  have hu := single_loss hv' _ he t
  rw [card_embeddings, hr.symm, (pole_degree ha hn hx hb).2.1] at hu
  rw [separableLoss_eq O F E E]
  simpa only [DVR.scaledLoss, self_index O F E, Nat.cast_one, inv_one, one_mul] using hu

end Ramification.ArtinSchreier
