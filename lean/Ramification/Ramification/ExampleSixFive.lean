/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.ChangeConstants
public import Curves.RadicalFiber
public import Curves.RadicalTower

/-! # Example 6.5 — equal inseparable degree and unequal slopes -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Ramification.Constants

open Polynomial Curves.ConstantExtension
open scoped TensorProduct

attribute [local instance] Curves.ConstantExtension.over
attribute [local instance low] lineOver

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]

theorem distinct : ¬ (1 - (p : ℤ)) ≡ 0 [ZMOD ((p ^ 2 * (p - 1) / 2 : ℕ) : ℤ)] := by
  have hp := (Fact.out : p.Prime).one_lt
  have hl : p ≤ p ^ 2 * (p - 1) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have : p ^ 2 ≤ p ^ 2 * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  rw [Int.modEq_iff_dvd]
  intro h
  have := Int.le_of_dvd (by omega : 0 < 0 - (1 - (p : ℤ))) h
  omega

/-- The fiber algebra with the given action of the ground field on K. -/
def Thickening (K : Type u) [Field K] [Algebra k K] (p : ℕ) (a : k) : Prop :=
  Nonempty (K ⊗[k] AdjoinRoot (X ^ p - C a) ≃ₐ[K] AdjoinRoot ((X : K[X]) ^ p))

variable [CharP k p]

theorem thickening (a : k) :
    let _ : Algebra k k := (iterateFrobenius k p 2).toAlgebra
    Thickening k p a := by
  intro _
  exact ⟨Curves.Radical.radicalFiber (K := k) p (a := a) (b := a ^ p)
    (by change (a ^ p) ^ p = a ^ p ^ 2; rw [← pow_mul, sq])⟩

def ReducedLine (k F : Type u) [Field k] [Field F] [Algebra k F] (p : ℕ)
    [Fact p.Prime] [CharP k p] : Prop :=
  let _ : Algebra k k := (iterateFrobenius k p 2).toAlgebra
  ∃ i : (base k k (projectiveLine F)).nilradical.subscheme ≅ projectiveLine k,
    i.hom.IsOver (Spec (.of k))

theorem reduced_twist (F : Type u) [Field F] [Algebra k F] [FiniteDimensional k F]
    [IsPurelyInseparable k F] (hd : finrank k F = p) :
    ReducedLine k F p := by
  unfold ReducedLine
  intro _
  have := line_curve k F
  have hp : Curves.HasPowers (p ^ 2) (algebraMap k k) := fun x ↦ ⟨x, rfl⟩
  have := reduction_curve k k (projectiveLine F) hp
  obtain ⟨r, hr⟩ := factor_power k F p 2 (by rw [hd]; nlinarith [(Fact.out : p.Prime).one_lt])
  exact reducedLine k F k r hr p

/-- Example 6.5 with the explicit constant extension k[X]/(X^p - a). -/
theorem exampleSixFive {a : k} (ha : ∀ b : k, b ^ p ≠ a) :
    let f := X ^ p - C a
    let _ : Fact (Irreducible f) := ⟨irreducible_X_pow_sub_C_of_prime Fact.out ha⟩
    let F := AdjoinRoot f
    ∃ (_ : FiniteDimensional k F) (_ : IsPurelyInseparable k F),
      finrank k F = p ∧ Pair k F p ∧
      (¬ (1 - (p : ℤ)) ≡ 0 [ZMOD ((p ^ 2 * (p - 1) / 2 : ℕ) : ℤ)]) ∧
      ReducedLine k F p ∧
      (let _ : Algebra k k := (iterateFrobenius k p 2).toAlgebra
       Thickening k p a) := by
  intro f _ F
  have hx : AdjoinRoot.root f ^ p ^ 1 = algebraMap k F a := by
    have h : aeval (AdjoinRoot.root f) (X ^ p - C a) = 0 :=
      (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    rw [pow_one]
    rwa [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  have hg := IntermediateField.adjoin_root_eq_top f
  have hd : finrank k F = p := (Curves.Radical.degree ha hx hg).trans (pow_one _)
  have hf : FiniteDimensional k F :=
    Module.finite_of_finrank_pos (hd.symm ▸ (Fact.out : p.Prime).pos)
  have hi := Curves.Radical.pure_top hx hg
  exact ⟨hf, hi, hd, pair k F p hd, distinct, reduced_twist F hd, thickening a⟩

end Ramification.Constants
