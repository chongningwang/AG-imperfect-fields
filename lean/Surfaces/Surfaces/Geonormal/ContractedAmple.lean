/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ContractedSurface
import Surfaces.Eff.UniformNegative
import Surfaces.Eff.Descent
import all Surfaces.Geonormal.NonnormalCases
import all Surfaces.Red.Intersection.CartierPairing

/-! # Ampleness on the target of the anisotropic contraction -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface Surfaces.Red.Modification
open Surfaces.Eff.Family TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal
open PointSequence

universe u

private theorem relation_three {N : Type*} [AddCommGroup N] (rank : Module.rank ℤ N = 2)
    (x y z : N) :
    ∃ a b d : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) ∧ a • x + b • y + d • z = 0 := by
  by_contra! bad
  have li : LinearIndependent ℤ ![x, y, z] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    apply of_not_not
    intro ne
    refine bad (g 0) (g 1) (g 2) ?_ hg
    fin_cases i
    · exact Or.inl ne
    · exact Or.inr (Or.inl ne)
    · exact Or.inr (Or.inr ne)
  have le := li.cardinal_lift_le_rank
  rw [rank] at le
  norm_num at le

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X}

open Scheme.Modules in
private theorem effective_ample (c : BadContraction h) {L : LineBundleClass c.W}
    (amp : L.IsAmple) :
    ∃ (M : LineBundleClass c.W) (H : SchemeWeilDivisor X),
      M.IsAmple ∧ h.line H = LineBundleClass.pullback c.π M ∧ ∀ i, 0 ≤ H i := by
  have := h.integral
  obtain ⟨n, hn, P, eq, s, mem, aff⟩ :=
    amp.exists_isAffineOpen_nonvanishingLocus (c.π (genericPoint X))
  let B := (InvertibleSheaf.pullback c.π).obj P
  have loc : ∃ t : Γ(B.obj, ⊤), B.obj.nonvanishingLocus t = c.π ⁻¹ᵁ P.obj.nonvanishingLocus s := by
    change _ ∈ Set.range (B.obj.nonvanishingLocus (U := ⊤))
    rw [range_nonvanishingLocus_eq_of_iso (eqToIso (InvertibleSheaf.pullback_obj_obj c.π P)) ⊤]
    exact ⟨_, pull_locus c.π P s aff⟩
  obtain ⟨t, ht⟩ := loc
  have nz : t ≠ 0 := by
    have m : genericPoint X ∈ B.obj.nonvanishingLocus t := ht.symm ▸ mem
    intro e
    rw [e, nonvanishingLocus_zero] at m
    exact m
  obtain ⟨H, eff, rep⟩ := h.divisor_of_nonzero B t nz
  exact ⟨mk P, H, eq.symm ▸ ample_power amp hn, rep.trans (pullback_mk c.π P).symm, eff⟩

private theorem positive_intersection {A : Model k} {Z : Scheme.{u}} [IsIntegral Z]
    [IsNormalScheme Z] [IsNoetherian Z] (q : Z ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (μ : A.X ⟶ Z) [IsModification μ] (Q : Scheme.CartierDivisor Z)
    (eff : 0 ≤ Q.toWeilDivisor) (ne : Q.toWeilDivisor ≠ 0)
    {L : LineBundleClass Z} {H D : SchemeWeilDivisor A.X}
    (line : A.regular.line H = pullback μ L) (amp : L.IsAmple)
    (rep : A.regular.line D = pullback μ Q.toLineBundleClass) :
    0 < A.regular.pairing D H := by
  obtain ⟨E, supp, lift⟩ := liftCartier (A := A) q μ Q
  rw [A.regular.pairing_congr (rep.trans lift.symm) H, map_add, LinearMap.add_apply,
    discrepancyOrthogonal line supp, add_zero]
  let C := Q.toWeilDivisor
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr ne
  let i := strictPrime μ j
  have out : ¬ IsClosed {μ (i : A.X)} :=
    fun cl ↦ Exceptional.outside A.regular q (σ := μ) ⟨i, cl⟩ ⟨j, rfl⟩
  have mem : i ∈ (strict μ C).support := by
    rw [Finsupp.mem_support_iff, strict_coeff]
    exact Finsupp.mem_support_iff.mp hj
  rw [expand_left]
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg (strict_effective μ eff a)
    (nefOfPullback line amp a)) ⟨i, mem, ?_⟩
  exact mul_pos (lt_of_le_of_ne (strict_effective μ eff i) (Finsupp.mem_support_iff.mp mem).symm)
    (positiveOffExceptional line amp i out)

private theorem ample_of_relation {Z : Scheme.{u}} {L M : LineBundleClass Z}
    (amp : M.IsAmple) {a b : ℤ} (eq : L ^ a * M ^ b = 1)
    {u v : ℤ} (pos : 0 < u) (nn : 0 ≤ v) (rel : a * u + b * v = 0)
    (ne : a ≠ 0 ∨ b ≠ 0) (big : v ≠ 0) : L.IsAmple := by
  have hv : 0 < v := lt_of_le_of_ne nn (Ne.symm big)
  have step (m n : ℤ) (hm : 0 < m) (hn : 0 < n) (e : L ^ m = M ^ n) : L.IsAmple := by
    apply IsAmple.of_pow (show 0 < m.toNat by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hm.le, e, ← Int.toNat_of_nonneg hn.le, zpow_natCast]
    exact ample_power amp (by omega)
  rcases lt_trichotomy 0 a with ha | ha | ha
  · have hb : b < 0 := by
      by_contra! hb
      linarith [mul_pos ha pos, mul_nonneg hb nn]
    exact step a (-b) ha (neg_pos.mpr hb) (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left eq)
  · subst a
    rw [zero_mul, zero_add] at rel
    exact False.elim ((mul_ne_zero (ne.resolve_left (by simp)) hv.ne') rel)
  · have hb : 0 < b := by
      by_contra! hb
      linarith [mul_neg_of_neg_of_pos ha pos, mul_nonpos_of_nonpos_of_nonneg hb nn]
    exact step (-a) b (neg_pos.mpr ha) hb (by rw [zpow_neg, eq_inv_of_mul_eq_one_left eq, inv_inv])

/-- Any two line classes on the contraction satisfy a nontrivial integral relation. -/
theorem BadContraction.line_relation (c : BadContraction h) (nn : Nonnormal h ω)
    (ani : AnisotropicCase h) (L M : LineBundleClass c.W) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ L ^ a * M ^ b = 1 := by
  have := h.integral
  have := c.modification
  obtain ⟨K, hk⟩ := h.line_surjective (LineBundleClass.mk ω)
  let A : Model k := ⟨X, inferInstance, h, K, h.serreTheory nn.canonical hk⟩
  obtain ⟨D, rep⟩ := h.line_surjective (pullback c.π L)
  obtain ⟨H, line⟩ := h.line_surjective (pullback c.π M)
  let π := (algebraic (X ↘ Spec (.of k))).mkQ
  let cl (V) := π (Additive.ofMul (h.line V))
  obtain ⟨a, b, d, nz, rel⟩ := relation_three ani.1 (cl D) (cl H) (cl (primeDiv c.i))
  let V := a • D + b • H + d • primeDiv c.i
  have alg : Additive.ofMul (h.line V) ∈ algebraic (X ↘ Spec (.of k)) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change π _ = 0
    simp only [V, h.line_add, line_zsmul, ofMul_mul, ofMul_zpow, map_add, map_smul]
    exact rel
  have zero : h.pairing V = 0 :=
    algebraicPullbackZero (A := A) (μ := 𝟙 X) (Category.id_comp _) alg (pullback_id _).symm
  have trivial := nn.picard _ ((numTrivial_rows h (A := V)).mpr fun i ↦ by
    rw [row, h.pairing_comm, zero, LinearMap.zero_apply])
  have contract := Exceptional.contracted (σ := c.π) ⟨c.i, c.contracted⟩
  have de : d = 0 := by
    have e : row h c.i V = 0 := by rw [row, h.pairing_comm, zero, LinearMap.zero_apply]
    unfold V at e
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      contract.zero rep, contract.zero line, row_prime] at e
    simpa [c.negative.ne] using e
  subst d
  refine ⟨a, b, by simpa using nz, ?_⟩
  apply modification_injective c.π
  rw [pullback_mul, pullback_zpow, pullback_zpow, pullback_one, ← rep, ← line]
  simpa only [V, zero_smul, add_zero, h.line_add, line_zsmul] using trivial

/-- On a nonnormal counterexample the numerical relation between pullbacks lifts to
an equality of powers, since numerically trivial line classes on X are trivial. -/
theorem BadContraction.positive (c : BadContraction h) (nn : Nonnormal h ω)
    (ani : AnisotropicCase h) (proj : ∃ L : LineBundleClass c.W, L.IsAmple)
    (Q : Scheme.CartierDivisor c.W) (eff : 0 ≤ Q.toWeilDivisor) (ne : Q.toWeilDivisor ≠ 0) :
    Q.toLineBundleClass.IsAmple := by
  have := h.integral
  have := c.modification
  obtain ⟨K, hk⟩ := h.line_surjective (LineBundleClass.mk ω)
  let A : Model k := ⟨X, inferInstance, h, K, h.serreTheory nn.canonical hk⟩
  obtain ⟨P, hp⟩ := proj
  obtain ⟨M, H, amp, line, he⟩ := effective_ample c hp
  obtain ⟨D, rep⟩ := h.line_surjective (pullback c.π Q.toLineBundleClass)
  have pos : 0 < h.pairing D H :=
    positive_intersection (A := A) (c.W ↘ Spec (.of k)) c.π Q eff ne line amp rep
  have nonneg : 0 ≤ h.pairing H H := by
    rw [expand_left]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (he i) (nefOfPullback (A := A) line amp i)
  have big : h.pairing H H ≠ 0 := by
    intro zero
    rw [h.pairing_comm, ani.2.1 H zero, LinearMap.zero_apply] at pos
    exact lt_irrefl _ pos
  obtain ⟨a, b, nz, eq⟩ := c.line_relation nn ani Q.toLineBundleClass M
  have zero : h.pairing (a • D + b • H) = 0 := by
    have line_eq : h.line (a • D + b • H) = h.line 0 := by
      rw [h.line_add, line_zsmul, line_zsmul, rep, line, ← pullback_zpow, ← pullback_zpow,
        ← pullback_mul, eq, pullback_one, h.line_zero]
    apply LinearMap.ext
    intro i
    rw [h.pairing_congr line_eq, map_zero, LinearMap.zero_apply]
  have r := LinearMap.congr_fun zero H
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply] at r
  exact ample_of_relation amp eq pos nonneg r nz big

end Surfaces.Geonormal
