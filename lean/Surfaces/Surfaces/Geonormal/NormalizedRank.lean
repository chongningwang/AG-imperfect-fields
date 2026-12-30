/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ContractedAmple
import all Surfaces.Geonormal.NonnormalCases
import Surfaces.Eff.CanonicalExists
import all Surfaces.Red.Intersection.CartierPairing

/-! # Picard ranks of the contraction and geometric normalization in Lemma 7.3 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface Surfaces.Red.Modification
open Surfaces.Eff.Family TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal
open PointSequence
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

universe u
variable {Y Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]

/-- Clear the finitely many prime multiplicities of a Cartier representative. -/
theorem power_from_target [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    {g : Z ⟶ Y} [IsDominant g] (homeo : IsHomeomorph g)
    (twice : ∀ W : SchemeWeilDivisor Y,
      ∃ Q : Scheme.CartierDivisor Y, Q.toWeilDivisor = (2 : ℤ) • W)
    (L : LineBundleClass Z) : ∃ (d : ℤ) (M : LineBundleClass Y), 0 < d ∧ L ^ d = pullback g M := by
  have lift (D : SchemeWeilDivisor Z) : ∃ (d : ℤ) (P : Scheme.CartierDivisor Z)
      (M : LineBundleClass Y), 0 < d ∧ P.toWeilDivisor = d • D ∧
        P.toLineBundleClass = pullback g M := by
    induction D using Finsupp.induction_linear with
    | zero =>
      refine ⟨1, 0, 1, by decide, by rw [← toWeilDivisorHom_apply, map_zero, smul_zero], ?_⟩
      rw [pullback_one]
      apply Additive.ofMul.injective
      rw [← toLineBundleClassHom_apply, map_zero]
      rfl
    | add D E hd he =>
      obtain ⟨d, P, M, hp, ep, lp⟩ := hd
      obtain ⟨e, Q, N, hq, eq, lq⟩ := he
      refine ⟨d * e, e • P + d • Q, M ^ e * N ^ d, mul_pos hp hq, ?_, ?_⟩
      · rw [← toWeilDivisorHom_apply, map_add, map_zsmul, map_zsmul, toWeilDivisorHom_apply,
          toWeilDivisorHom_apply, ep, eq, smul_smul, smul_smul, mul_comm e d, smul_add]
      rw [pullback_mul, pullback_zpow, pullback_zpow, ← lp, ← lq]
      apply Additive.ofMul.injective
      rw [← toLineBundleClassHom_apply, map_add, map_zsmul, map_zsmul,
        toLineBundleClassHom_apply, toLineBundleClassHom_apply]
      rfl
    | single i a =>
      obtain ⟨n, P, M, hn, eq, rep⟩ := prime_from_target homeo twice i
      refine ⟨n, a • P, M ^ a, by exact_mod_cast hn, ?_, ?_⟩
      · rw [← toWeilDivisorHom_apply, map_zsmul, toWeilDivisorHom_apply, eq,
          ← Nat.cast_smul_eq_nsmul ℤ, smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [pullback_zpow, ← rep]
      apply Additive.ofMul.injective
      rw [← toLineBundleClassHom_apply, map_zsmul, toLineBundleClassHom_apply]
      rfl
  obtain ⟨Q, rfl⟩ := toLineBundleClass_surjective L
  obtain ⟨d, P, M, pos, eq, rep⟩ := lift Q.toWeilDivisor
  have e : P = d • Q := toWeilDivisor_injective (by
    rw [eq, ← toWeilDivisorHom_apply (d • Q), map_zsmul, toWeilDivisorHom_apply])
  refine ⟨d, M, pos, ?_⟩
  rw [← rep, e]
  apply Additive.ofMul.injective
  rw [← toLineBundleClassHom_apply (d • Q), map_zsmul, toLineBundleClassHom_apply]
  rfl

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X}

omit [AlgebraicGeometry.IsIntegral Z] [IsNormalScheme Z] [AlgebraicGeometry.IsNoetherian Z] in
private theorem rank_le_of_powers (c : BadContraction h) (nn : Nonnormal h ω)
    (ani : AnisotropicCase h) (g : Z ⟶ c.W)
    (powers : ∀ L : LineBundleClass Z, ∃ (d : ℤ) (M : LineBundleClass c.W),
      0 < d ∧ L ^ d = pullback g M)
    {K : Type u} [Field K] (q : Z ⟶ Spec (.of K)) : Module.rank ℤ (NeronSeveri q) ≤ 1 := by
  by_contra! lt
  have two : ↑(2 : ℕ) ≤ Module.rank ℤ (NeronSeveri q) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add_one, Cardinal.natCast_add_one_le_iff,
      Nat.cast_one]
    exact lt
  obtain ⟨v, li⟩ := Module.le_rank_iff.mp two
  let π := (algebraic q).mkQ
  obtain ⟨L, hl⟩ := (algebraic q).mkQ_surjective (v 0)
  obtain ⟨M, hm⟩ := (algebraic q).mkQ_surjective (v 1)
  obtain ⟨d, U, hd, hu⟩ := powers L.toMul
  obtain ⟨e, V, he, hv⟩ := powers M.toMul
  obtain ⟨a, b, nz, eq⟩ := c.line_relation nn ani U V
  have rel := congrArg (pullback g) eq
  rw [pullback_mul, pullback_zpow, pullback_zpow, ← hu, ← hv, pullback_one] at rel
  have zero : (a * d) • L + (b * e) • M = 0 := by
    rw [mul_smul, mul_smul]
    exact congrArg Additive.ofMul rel
  have dep : ∑ i, (![a * d, b * e] i) • v i = 0 := by
    rw [Fin.sum_univ_two, ← hl, ← hm]
    change (a * d) • π L + (b * e) • π M = 0
    rw [← map_smul, ← map_smul, ← map_add, zero, map_zero]
  have z := Fintype.linearIndependent_iff.mp li _ dep
  rcases nz with ha | hb
  · exact mul_ne_zero ha hd.ne' (z 0)
  · exact mul_ne_zero hb he.ne' (z 1)

/-- The contracted negative curve removes one of the two independent classes. -/
theorem BadContraction.rank_le (c : BadContraction h) (nn : Nonnormal h ω)
    (ani : AnisotropicCase h) {g : Z ⟶ c.W} [IsDominant g] (homeo : IsHomeomorph g)
    (twice : ∀ W : SchemeWeilDivisor c.W,
      ∃ Q : Scheme.CartierDivisor c.W, Q.toWeilDivisor = (2 : ℤ) • W)
    {K : Type u} [Field K] (q : Z ⟶ Spec (.of K)) : Module.rank ℤ (NeronSeveri q) ≤ 1 := by
  exact rank_le_of_powers c nn ani g (power_from_target homeo twice) q

private theorem rank_pos_of_model {K : Type u} [Field K] [Z.Over (Spec (.of K))]
    [IsProper (Z ↘ Spec (.of K))] (A : Model K) (μ : A.X ⟶ Z) [IsModification μ]
    (over : μ ≫ Z ↘ Spec (.of K) = A.X ↘ Spec (.of K)) {L : LineBundleClass Z}
    (amp : L.IsAmple) (j : CodimensionOnePoint Z) :
    1 ≤ Module.rank ℤ (NeronSeveri (Z ↘ Spec (.of K))) := by
  obtain ⟨H, line⟩ := A.regular.line_surjective (pullback μ L)
  let i := strictPrime μ j
  have out : ¬ IsClosed {μ (i : A.X)} :=
    fun cl ↦ Exceptional.outside A.regular (Z ↘ Spec (.of K)) (σ := μ) ⟨i, cl⟩ ⟨j, rfl⟩
  have pos := positiveOffExceptional (A := A) line amp i out
  let π := (algebraic (Z ↘ Spec (.of K))).mkQ
  rw [← Nat.cast_one, Module.le_rank_iff]
  refine ⟨fun _ ↦ π (Additive.ofMul L), Fintype.linearIndependent_iff.mpr ?_⟩
  intro f eq t
  rw [Fin.sum_univ_one, ← map_smul] at eq
  have alg : f 0 • Additive.ofMul L ∈ algebraic (Z ↘ Spec (.of K)) :=
    (Submodule.Quotient.mk_eq_zero _).mp eq
  have zero := algebraicPullbackZero (A := A) over alg (D := f 0 • H) (by
    change A.regular.line _ = pullback μ (L ^ f 0)
    rw [line_zsmul, line, pullback_zpow])
  have r : row A.regular i (f 0 • H) = 0 := by
    rw [row, A.regular.pairing_comm, zero, LinearMap.zero_apply]
  rw [map_zsmul, smul_eq_mul] at r
  rw [Subsingleton.elim t 0]
  exact (mul_eq_zero.mp r).resolve_right pos.ne'

open Scheme.Modules in
/-- On a resolution the strict transform of a prime detects every nonzero multiple
of the ample class, including modulo algebraic equivalence. -/
theorem rank_pos {K : Type u} [Field K] [IsAlgClosed K] [Z.Over (Spec (.of K))]
    [IsProper (Z ↘ Spec (.of K))] (resolve : SurfaceResolution K)
    (dim : topologicalKrullDim Z = 2) {L : LineBundleClass Z} (amp : L.IsAmple)
    (j : CodimensionOnePoint Z) : 1 ≤ Module.rank ℤ (NeronSeveri (Z ↘ Spec (.of K))) := by
  have constants : Function.Bijective (baseRingToGlobalSections K Z) := by
    refine ⟨(baseRingToGlobalSections K Z).injective, ?_⟩
    intro x
    obtain ⟨z, rfl⟩ := (Z.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace K).2 x
    refine ⟨(Scheme.ΓSpecIso (.of K)).hom z, ?_⟩
    rw [baseRingToGlobalSections_apply]
    simp
  obtain ⟨T⟩ := resolve dim ⟨L, amp⟩ constants
  obtain ⟨ω, can⟩ := CanonicalExistence.canonicalExists K T.regular
  obtain ⟨D, rep⟩ := T.regular.line_surjective (mk ω)
  let A : Model K := ⟨T.Y, T.over, T.regular, D, T.regular.serreTheory can rep⟩
  exact rank_pos_of_model A T.σ T.comm amp j

omit [IsNormalScheme Z] [AlgebraicGeometry.IsNoetherian Z] in
private theorem surface_prime (dim : topologicalKrullDim Z = 2) :
    Nonempty (CodimensionOnePoint Z) := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight, ← Order.krullDim_eq_iSup_coheight,
    Order.krullDim_eq_iSup_coheight_of_nonempty, ← WithBot.coe_ofNat,
    WithBot.coe_eq_coe] at dim
  obtain ⟨x, hx⟩ := lt_iSup_iff.mp (show 1 < ⨆ x : Z, Order.coheight x by rw [dim]; decide)
  have fin := (le_iSup Order.coheight x).trans_eq dim
  obtain ⟨y, _, hy⟩ := (Order.coe_lt_coheight_iff (n := 1)
    (fin.trans_lt (by decide))).mp (by simpa using hx)
  exact ⟨y, by simpa using hy⟩

/-- Lemma 7.3(1). The original regular surface already resolves the contraction. -/
theorem BadContraction.picard_one (c : BadContraction h) (nn : Nonnormal h ω)
    (ani : AnisotropicCase h) (proj : ∃ L : LineBundleClass c.W, L.IsAmple) :
    Module.rank ℤ (NeronSeveri (c.W ↘ Spec (.of k))) = 1 := by
  refine le_antisymm (rank_le_of_powers c nn ani (𝟙 c.W)
    (fun L ↦ ⟨1, L, by decide, by rw [zpow_one, pullback_id]⟩) _) ?_
  obtain ⟨L, amp⟩ := proj
  obtain ⟨j⟩ := surface_prime c.dimension
  obtain ⟨D, rep⟩ := h.line_surjective (LineBundleClass.mk ω)
  let A : Model k := ⟨X, inferInstance, h, D, h.serreTheory nn.canonical rep⟩
  have := c.modification
  exact rank_pos_of_model A c.π c.base amp j

end Surfaces.Geonormal
