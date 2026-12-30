/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Pairs
public import Ramification.Centered
public import Mathlib.Tactic.TFAE

/-! # Conductor duality and the functional equation (Theorem 2.4) -/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing

namespace Ramification.DVR

variable {R B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing B] [Algebra R B] {A : Subalgebra R B} {n : ℕ} {a : Fin n → ℕ}
  {π : R} {m : ℕ}

/-- Freeness of the R-dual on one generator for the A-action by precomposition
with multiplication. This is the relative Gorenstein condition in the paper. -/
def IsGorenstein (A : Subalgebra R B) : Prop :=
  ∃ ρ : Dual R A, ∀ f : Dual R A, ∃! x : A, ∀ y : A, f y = ρ (x * y)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem gorenstein_iff_generator : IsGorenstein A ↔ Nonempty (Generator A) := by
  constructor
  · rintro ⟨ρ, hρ⟩
    let p : A →ₗ[R] Dual R A :=
      { toFun := fun x ↦ ρ.comp (LinearMap.mulLeft R x)
        map_add' := by intros; ext; simp [add_mul]
        map_smul' := by intros; ext; simp }
    have hb : Function.Bijective p := by
      constructor
      · intro x y hxy
        exact (hρ (p x)).unique (fun _ ↦ rfl) (fun z ↦ LinearMap.congr_fun hxy z)
      · intro f
        obtain ⟨x, hx, -⟩ := hρ f
        exact ⟨x, LinearMap.ext fun y ↦ (hx y).symm⟩
    refine ⟨⟨LinearEquiv.ofBijective p hb, fun x y ↦ ?_⟩⟩
    change ρ (x * y) = ρ (1 * (x * y))
    rw [one_mul]
  · rintro ⟨g⟩
    refine ⟨g.pairing 1, fun f ↦ ⟨g.pairing.symm f, fun y ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rw [← g.product, LinearEquiv.apply_symm_apply]
    · apply g.pairing.injective
      rw [LinearEquiv.apply_symm_apply]
      exact LinearMap.ext fun y ↦ (g.product x y).trans (hx y).symm

variable [Free R B] [Module.Finite R B] [NeZero n] (g : Generator A)
  (s : Diagonal A.toSubmodule a) (hπ : Irreducible π) (h : IsConductorExponent A π m)

local notation "ι" => A.toSubmodule.subtype

include s in
theorem Diagonal.loss_eq : loss ι = Ramification.loss a := by
  have hr : 0 < finrank R (LinearMap.range ι) := by
    rw [Submodule.range_subtype, finrank_eq_card_basis s.inside, Fintype.card_fin]
    exact NeZero.pos n
  obtain ⟨t, ht⟩ := s.inclusion_smith
  rw [funext (loss_smith ι hr t), ht]

include g s hπ h in
omit [Module.Finite R B] [NeZero n] in
/-- The derivative of the complex centered rank measures the conductor quotient. -/
theorem twice_centered_deriv :
    2 * deriv (centered a m) 0 =
      ((Module.length R (defect A π m)).toNat : ℂ) / n := by
  have he := length_defect g s hπ h
  rw [defect_length_nat g s hπ h, ← Nat.cast_add, Nat.cast_inj] at he
  have hc : ((n * m - 2 * ∑ i, a i : ℕ) : ℂ) + 2 * ∑ i, (a i : ℂ) = n * (m : ℂ) := by
    exact_mod_cast he
  rw [(centered_deriv a m).deriv, defect_length_nat g s hπ h, ENat.toNat_natCast,
    ← mul_div_assoc, eq_sub_iff_add_eq.mpr hc]
  ring

include g s hπ h in
theorem eq_of_higherOdd (hv : HigherOddVanish (loss ι)) :
    conductor A = powerLattice A π m := by
  have hr : 0 < finrank R (LinearMap.range ι) := by
    rw [Submodule.range_subtype, finrank_eq_card_basis s.inside, Fintype.card_fin]
    exact NeZero.pos n
  have hl := linear_of_higherOdd (loss_analytic ι hr) hv
  rw [s.loss_eq, (Ramification.hasDerivAt_loss_zero _).deriv] at hl
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty a
  have hm := max_le_slope a hl i
  rw [← hi, s.max_eq hπ h, mean, Fintype.card_fin, ← mul_div_assoc] at hm
  have hle : n * m ≤ 2 * ∑ i, a i := by
    rw [mul_comm]
    exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mp hm
  rw [← defect_zero_iff h, defect_length_nat g s hπ h, Nat.sub_eq_zero_of_le hle, Nat.cast_zero]

include g s hπ h in
/-- The five equivalent conditions of Theorem 2.4(2), in manuscript order. -/
theorem conductor_tfae (ha : Monotone a) :
    List.TFAE [conductor A = powerLattice A π m,
      ∀ i : Fin n, a i + a i.rev = m,
      ∀ z : ℂ, centered a m z = centered a m (-z),
      ∀ t : ℝ, loss ι t - loss ι (-t) = m * t,
      HigherOddVanish (loss ι)] := by
  tfae_have 1 → 2 := pairs_of_eq g s hπ h ha
  tfae_have 2 → 3 := centered_even a m
  tfae_have 3 → 4 := by
    rw [s.loss_eq]
    exact functional_of_even a m
  tfae_have 4 → 5 := by
    apply higherOdd_of_linear
    apply loss_analytic
    rw [Submodule.range_subtype, finrank_eq_card_basis s.inside, Fintype.card_fin]
    exact NeZero.pos n
  tfae_have 5 → 1 := eq_of_higherOdd g s hπ h
  tfae_finish

/-- Theorem 2.4. Starting from the two equal positive ranks and a free rank-one
dual, produce the ordered Smith list and the least conductor exponent, and prove
all three assertions for the original inclusion. -/
theorem conductor_duality (hrank : finrank R A = finrank R B) (hpos : 0 < finrank R B)
    (hG : IsGorenstein A) (hπ : Irreducible π) :
    ∃ (a : Fin (finrank R B) → ℕ) (m : ℕ),
      Monotone a ∧ Nonempty (Diagonal A.toSubmodule a) ∧ IsConductorExponent A π m ∧
      Nonempty (Diagonal (conductor A) a) ∧
      2 * deriv (centered a m) 0 =
        ((Module.length R (defect A π m)).toNat : ℂ) / finrank R B ∧
      List.TFAE [conductor A = powerLattice A π m,
        ∀ i : Fin (finrank R B), a i + a i.rev = m,
        ∀ z : ℂ, centered a m z = centered a m (-z),
        ∀ t : ℝ, loss ι t - loss ι (-t) = m * t,
        HigherOddVanish (loss ι)] ∧
      ((∀ x ∈ conductor A, π • x ∈ powerLattice A π m) →
        (∀ i : Fin (finrank R B), a i + a i.rev + 1 = m ∨ a i + a i.rev = m) ∧
        ↑(Finset.univ.filter fun i : Fin (finrank R B) ↦ a i + a i.rev + 1 = m).card =
          Module.length R (defect A π m)) := by
  obtain ⟨g⟩ := gorenstein_iff_generator.mp hG
  obtain ⟨a, ha, ⟨s⟩⟩ := Diagonal.exists_sorted A.toSubmodule hrank
  have : NeZero (finrank R B) := ⟨hpos.ne'⟩
  have hm := s.conductorExponent hπ
  exact ⟨a, _, ha, ⟨s⟩, hm, ⟨g.conductorDiagonal hπ hm s⟩, twice_centered_deriv g s hπ hm,
    conductor_tfae g s hπ hm ha, one_step g s hπ hm ha⟩

end Ramification.DVR
