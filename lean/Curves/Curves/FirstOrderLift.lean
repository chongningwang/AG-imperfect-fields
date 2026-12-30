/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.AdjustConstants
public import TauCeti.RingTheory.Smooth.Field
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Derivation.ToSquareZero

/-! # First-order lifts for adjusted constants -/

@[expose] public section
noncomputable section

open IsLocalRing

universe u

namespace Curves.AdjustsConstants

variable {k P S T : Type u} [Field k] [CommRing P] [CommRing S] [CommRing T]
  [IsLocalRing T] [Algebra k T]

theorem coefficient_of_perfect (F : Type*) [Field F] [PerfectField F] [Algebra F T]
    (ht : maximalIdeal T ^ 2 = ⊥) :
    ∃ s : ResidueField T →+* T, ∀ x, residue T (s x) = x := by
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_lift (maximalIdeal T) ⟨2, ht⟩
    (AlgHom.id F (ResidueField T))
  exact ⟨s.toRingHom, fun x ↦ DFunLike.congr_fun hs x⟩

include k in
theorem coefficient (ht : maximalIdeal T ^ 2 = ⊥) :
    ∃ s : ResidueField T →+* T, ∀ x, residue T (s x) = x := by
  obtain _ | ⟨p, hp, hc⟩ := CharP.exists' k
  · exact coefficient_of_perfect k ht
  · let _ : Algebra (ZMod p) T := ((algebraMap k T).comp (ZMod.castHom dvd_rfl k)).toAlgebra
    exact coefficient_of_perfect (ZMod p) ht

variable [Algebra k S]

theorem lift (h : AdjustsConstants (algebraMap k S)) (ht : maximalIdeal T ^ 2 = ⊥)
    (g : S →ₐ[k] ResidueField T) :
    ∃ f : S →ₐ[k] T, ∀ x, residue T (f x) = g x := by
  obtain ⟨s, hs⟩ := coefficient (k := k) ht
  obtain ⟨w, hw, he⟩ := h T ht (s.comp g.toRingHom) (algebraMap k T)
    (fun x ↦ (hs _).trans (g.commutes x))
  exact ⟨{ w with commutes' := DFunLike.congr_fun hw }, fun x ↦ (he x).trans (hs _)⟩

variable [IsLocalRing P] [Algebra k P] [Algebra P S] [IsScalarTower k P S]

abbrev tangentRing (P : Type u) [CommRing P] [IsLocalRing P] := P ⧸ maximalIdeal P ^ 2

scoped instance tangent_local (P : Type u) [CommRing P] [IsLocalRing P] :
    IsLocalRing (tangentRing P) := by
  have : Nontrivial (tangentRing P) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal P).ne_top (Ideal.pow_le_self (by decide)))
  exact .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem tangent_sq (P : Type u) [CommRing P] [IsLocalRing P] :
    maximalIdeal (tangentRing P) ^ 2 = ⊥ := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (maximalIdeal P ^ 2))
    Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.map_quotient_self]

theorem lift_quotient [Nontrivial S] (h : AdjustsConstants (algebraMap k S))
    (hs : Function.Surjective (algebraMap P S)) :
    ∃ f : P →ₐ[k] tangentRing P, (∀ x, residue _ (f x) =
      residue _ (algebraMap P (tangentRing P) x)) ∧
      ∀ x ∈ RingHom.ker (algebraMap P S), f x = 0 := by
  let T := tangentRing P
  let g := IsScalarTower.toAlgHom k P (ResidueField T)
  have hg : RingHom.ker (algebraMap P S) ≤ RingHom.ker g := by
    have hle := le_maximalIdeal (RingHom.ker_ne_top (algebraMap P S))
    intro x hx
    apply (residue_eq_zero_iff _).mpr
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (maximalIdeal P ^ 2))
      Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ (hle hx)
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := IsScalarTower.toAlgHom k P S) hs
  let a := Ideal.Quotient.liftₐ (RingHom.ker (algebraMap P S)) g hg
  obtain ⟨l, hl⟩ := lift h (tangent_sq P) (a.comp e.symm.toAlgHom)
  refine ⟨l.comp (IsScalarTower.toAlgHom k P S), fun x ↦ (hl _).trans ?_, ?_⟩
  · change a (e.symm (e (Ideal.Quotient.mk _ x))) = _
    rw [e.symm_apply_apply]
    rfl
  · intro x hx
    change l (algebraMap P S x) = 0
    rw [RingHom.mem_ker.mp hx, map_zero]

end Curves.AdjustsConstants
