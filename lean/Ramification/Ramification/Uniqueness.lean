/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Rules

/-! # The three rules characterize weighted rank (Remark 2.2)

A nonzero map and its nonzero Smith diagonal factor through one another. This
removes zero rows and columns without assuming any value for the zero map.
-/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing
namespace Ramification.DVR

universe u

/-- An analytic assignment satisfying the three rules only for positive parameters.
The value at the zero map plays no role. -/
structure RankRule (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] where
  value {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Free R M] [Module.Finite R M] [Free R N] [Module.Finite R N] : (M →ₗ[R] N) → ℝ → ℝ
  analytic {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Free R M] [Module.Finite R M] [Free R N] [Module.Finite R N]
    (φ : M →ₗ[R] N) : φ ≠ 0 → AnalyticOnNhd ℝ (value φ) Set.univ
  scalar {c : R} (hc : c ≠ 0) {t : ℝ} (ht : 0 < t) :
    value (LinearMap.mulLeft R c) t = Real.exp (-t * ((addVal R c).toNat : ℝ))
  comp {M N P Q : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Free R M] [Module.Finite R M] [Free R N] [Module.Finite R N]
    [Free R P] [Module.Finite R P] [Free R Q] [Module.Finite R Q]
    (φ : M →ₗ[R] N) (A : N →ₗ[R] Q) (B : P →ₗ[R] M) (h : A ∘ₗ φ ∘ₗ B ≠ 0)
    {t : ℝ} (ht : 0 < t) : value (A ∘ₗ φ ∘ₗ B) t ≤ value φ t
  prod {M N P Q : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Free R M] [Module.Finite R M] [Free R N] [Module.Finite R N]
    [Free R P] [Module.Finite R P] [Free R Q] [Module.Finite R Q]
    (φ : M →ₗ[R] N) (ψ : P →ₗ[R] Q) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) {t : ℝ} (ht : 0 < t) :
    value (φ.prodMap ψ) t = value φ t + value ψ t

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Existence for the characterization in Remark 2.2. -/
def canonicalRule (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    RankRule R where
  value := weightedRank
  analytic φ _ t _ := weightedRank_analytic φ t
  scalar hc _ _ := weightedRank_scalar hc _
  comp φ A B _ _ ht := weightedRank_comp φ A B ht.le
  prod φ ψ _ _ _ _ := weightedRank_prodMap φ ψ _

namespace RankRule

variable (w : RankRule R) {M N P Q : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [Free R M] [Module.Finite R M] [Free R N] [Module.Finite R N]
  [Free R P] [Module.Finite R P] [Free R Q] [Module.Finite R Q]

private theorem factor (φ : M →ₗ[R] N) (ψ : P →ₗ[R] Q) (hφ : φ ≠ 0)
    (A : Q →ₗ[R] N) (B : M →ₗ[R] P) (C : N →ₗ[R] Q) (D : P →ₗ[R] M)
    (h : A ∘ₗ ψ ∘ₗ B = φ) (k : C ∘ₗ φ ∘ₗ D = ψ) {t : ℝ} (ht : 0 < t) :
    w.value φ t = w.value ψ t := by
  have hψ : ψ ≠ 0 := fun e ↦ hφ (by rw [← h, e]; simp)
  exact le_antisymm (h ▸ w.comp ψ A B (h ▸ hφ) ht : w.value φ t ≤ w.value ψ t)
    (k ▸ w.comp φ C D (k ▸ hψ) ht : w.value ψ t ≤ w.value φ t)

private theorem conjugate (φ : M →ₗ[R] M) (ψ : N →ₗ[R] N) (hφ : φ ≠ 0)
    (e : M ≃ₗ[R] N) (he : ∀ x, e (φ x) = ψ (e x)) {t : ℝ} (ht : 0 < t) :
    w.value φ t = w.value ψ t := by
  refine w.factor φ ψ hφ e.symm.toLinearMap e.toLinearMap e.toLinearMap e.symm.toLinearMap
    (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun y ↦ ?_) ht
  · exact e.symm_apply_eq.mpr (he x).symm
  · exact (he (e.symm y)).trans (by rw [e.apply_symm_apply])

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem diag_ne_zero {n : ℕ} {a : Fin (n + 1) → R} (ha : ∀ i, a i ≠ 0) :
    LinearMap.mulLeft R a ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h 1
  rw [LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply] at e
  exact ha 0 (congrFun e 0)

private theorem diagonal {t : ℝ} (ht : 0 < t) (n : ℕ) (a : Fin (n + 1) → R)
    (ha : ∀ i, a i ≠ 0) :
    w.value (LinearMap.mulLeft R a) t = Ramification.weightedRank
      (fun i ↦ (addVal R (a i)).toNat) t := by
  induction n with
  | zero =>
    rw [w.conjugate _ (LinearMap.mulLeft R (a 0)) (diag_ne_zero ha)
      (LinearEquiv.funUnique (Fin 1) R R) (fun _ ↦ rfl) ht, w.scalar (ha 0) ht]
    rw [Ramification.weightedRank, Fin.sum_univ_one]
  | succ n ih =>
    let b := fun i : Fin (n + 1) ↦ a i.succ
    let f := LinearMap.mulLeft R (a 0)
    let g := LinearMap.mulLeft R b
    have hf : f ≠ 0 := by
      intro h
      exact ha 0 (by simpa [f] using LinearMap.congr_fun h 1)
    have hb : ∀ i, b i ≠ 0 := fun i ↦ ha i.succ
    rw [w.conjugate _ (f.prodMap g) (diag_ne_zero ha)
      (Fin.consLinearEquiv R (fun _ : Fin (n + 2) ↦ R)).symm (fun _ ↦ rfl) ht,
      w.prod f g hf (diag_ne_zero hb) ht]
    unfold f g
    rw [w.scalar (ha 0) ht, ih b hb]
    rw [Ramification.weightedRank, Ramification.weightedRank, Fin.sum_univ_succ (n := n + 1)]

private theorem smith (φ : M →ₗ[R] N) (hφ : φ ≠ 0)
    {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm (LinearMap.range φ) ι r)
    {t : ℝ} (ht : 0 < t) :
    w.value φ t = w.value (LinearMap.mulLeft R s.a) t := by
  let b := Pi.basisFun R (Fin r)
  let D := LinearMap.mulLeft R s.a
  let i := b.constr R (fun j ↦ s.bM (s.f j))
  let p := s.bN.equivFun.toLinearMap ∘ₗ φ.rangeRestrict
  let q := LinearMap.pi (fun j ↦ s.bM.coord (s.f j))
  obtain ⟨l, hl⟩ := Module.projective_lifting_property φ.rangeRestrict
    s.bN.equivFun.symm.toLinearMap φ.surjective_rangeRestrict
  have eq : q ∘ₗ φ = D ∘ₗ p := by
    refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
    exact LinearMap.congr_fun (s.coord_apply_embedding_eq_smul_coord (i := j)) (φ.rangeRestrict x)
  refine w.factor φ D hφ i p q l ?_ ?_ ht
  · have hi : i ∘ₗ D ∘ₗ s.bN.equivFun.toLinearMap = (LinearMap.range φ).subtype := by
      apply s.bN.ext
      intro j
      have he : s.bN.equivFun (s.bN j) = b j := by
        ext k
        simp [b, Pi.single_apply, eq_comm]
      have hd : D (b j) = s.a j • b j := by
        ext k
        simp [D, b, Pi.single_apply]
        split <;> grind
      change i (D (s.bN.equivFun (s.bN j))) = (s.bN j : N)
      rw [he, hd, map_smul, show i (b j) = s.bM (s.f j) from b.constr_basis _ _ _, s.snf]
    exact LinearMap.ext fun x ↦ LinearMap.congr_fun hi (φ.rangeRestrict x)
  · rw [← LinearMap.comp_assoc, eq, LinearMap.comp_assoc]
    have hp : p ∘ₗ l = LinearMap.id := by
      unfold p
      rw [LinearMap.comp_assoc, hl]
      exact LinearMap.ext fun x ↦ s.bN.equivFun.apply_symm_apply x
    rw [hp, LinearMap.comp_id]

theorem unique_pos (φ : M →ₗ[R] N) (hφ : φ ≠ 0) {t : ℝ} (ht : 0 < t) :
    w.value φ t = weightedRank φ t := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  cases r with
  | zero =>
    exfalso
    apply hφ
    apply LinearMap.ext
    intro x
    have h := s.bN.sum_repr (φ.rangeRestrict x)
    rw [Fin.sum_univ_zero] at h
    exact congrArg Subtype.val h.symm
  | succ n =>
    rw [w.smith φ hφ s ht, w.diagonal ht n s.a (diagonal_ne_zero s), weightedRank_smith φ s]
    rfl

/-- The three rules on the positive half-line determine every nonzero map's rank on ℝ. -/
theorem unique (φ : M →ₗ[R] N) (hφ : φ ≠ 0) : w.value φ = weightedRank φ := by
  apply (w.analytic φ hφ).eq_of_eventuallyEq (fun t _ ↦ weightedRank_analytic φ t) (z₀ := 1)
  filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact w.unique_pos φ hφ ht

theorem unique_loss (φ : M →ₗ[R] N) (hφ : φ ≠ 0) (t : ℝ) :
    -Real.log (w.value φ t / w.value φ 0) = loss φ t := by
  rw [w.unique φ hφ, weightedRank_zero, loss, hilbertPolynomial_one]

end RankRule
end Ramification.DVR
