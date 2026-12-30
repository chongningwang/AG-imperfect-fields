/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Diagonal

/-! # Conductor duality for a finite free order (Theorem 2.4)

Use the perfect multiplication pairing on the order. Clearing denominators by a
common power of the uniformizer lets us work entirely over the base DVR.
-/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing

namespace Ramification.DVR

variable {R B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing B] [Algebra R B] {A : Subalgebra R B} {n : ℕ} {a : Fin n → ℕ}
  {π : R} {m : ℕ}

/-- The conductor, viewed inside the smaller algebra. -/
def conductor (A : Subalgebra R B) : Submodule R A where
  carrier := {x | ∀ b : B, (x : B) * b ∈ A}
  zero_mem' b := by simp
  add_mem' {x y} hx hy b := by
    rw [Subalgebra.coe_add, add_mul]
    exact A.add_mem (hx b) (hy b)
  smul_mem' z x hx b := by
    rw [Subalgebra.coe_smul, smul_mul_assoc]
    exact A.toSubmodule.smul_mem z (hx b)

/-- The part of πᵐB in A. At the conductor exponent it is all of πᵐB. -/
def powerLattice (A : Subalgebra R B) (π : R) (m : ℕ) : Submodule R A :=
  (LinearMap.range (π ^ m • (LinearMap.id : B →ₗ[R] B))).comap A.val.toLinearMap

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem mem_powerLattice (x : A) :
    x ∈ powerLattice A π m ↔ ∃ b : B, π ^ m • b = (x : B) := Iff.rfl

/-- The Gorenstein generator written as the perfect pairing x,y ↦ ρ(xy). -/
structure Generator (A : Subalgebra R B) where
  pairing : A ≃ₗ[R] Dual R A
  product : ∀ x y : A, pairing x y = pairing 1 (x * y)

/-- The conductor exponent is the least power carrying B into A. -/
def IsConductorExponent (A : Subalgebra R B) (π : R) (m : ℕ) : Prop :=
  IsLeast {j : ℕ | ∀ b : B, π ^ j • b ∈ A} m

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem power_le_conductor (h : IsConductorExponent A π m) :
    powerLattice A π m ≤ conductor A := by
  intro x hx b
  obtain ⟨y, hy⟩ := (mem_powerLattice x).mp hx
  rw [← hy, smul_mul_assoc]
  exact h.1 (y * b)

namespace Diagonal

variable (s : Diagonal A.toSubmodule a) (hπ : Irreducible π)

include s hπ in
theorem conductorExponent : IsConductorExponent A π (Finset.univ.sup a) := by
  have iff (j : ℕ) : (∀ b : B, π ^ j • b ∈ A) ↔ Finset.univ.sup a ≤ j := by
    change (∀ b : B, π ^ j • b ∈ A.toSubmodule) ↔ _
    rw [s.smul_le_iff, hπ.addVal_pow]
    simp [Finset.sup_le_iff]
  exact ⟨(iff _).mpr le_rfl, fun j hj ↦ (iff j).mp hj⟩

end Diagonal

namespace Generator

variable (g : Generator A) (hπ : Irreducible π) (h : IsConductorExponent A π m)

/-- Restrict a functional on B to A and represent it by the perfect pairing. -/
def restrict : Dual R B →ₗ[R] A :=
  g.pairing.symm.toLinearMap ∘ₗ A.val.toLinearMap.dualMap

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem eval_restrict (f : Dual R B) (x : A) :
    g.pairing (g.restrict f) x = f x := by
  change g.pairing (g.pairing.symm _) x = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

include hπ h in
theorem restrict_injective : Function.Injective g.restrict := by
  intro f f' he
  ext b
  apply smul_right_injective R (pow_ne_zero m hπ.ne_zero)
  change π ^ m • f b = π ^ m • f' b
  rw [← map_smul, ← map_smul]
  let x : A := ⟨_, h.1 b⟩
  exact (g.eval_restrict f x).symm.trans ((congrArg (fun y ↦ g.pairing y x) he).trans
    (g.eval_restrict f' x))

include hπ h in
omit [IsDiscreteValuationRing R] in
theorem range_restrict [IsTorsionFree R B] : LinearMap.range g.restrict = conductor A := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩ b
    let y := g.restrict (f.comp (LinearMap.mulLeft R b))
    let z : A := ⟨_, h.1 b⟩
    have he : g.restrict f * z = π ^ m • y := by
      apply g.pairing.injective
      ext w
      rw [g.product, mul_assoc, ← g.product, g.eval_restrict, map_smul, LinearMap.smul_apply]
      unfold y
      rw [g.eval_restrict, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_smul,
        Subalgebra.coe_mul]
      exact congrArg f (smul_mul_assoc _ _ _)
    have he' : (g.restrict f : B) * b = (y : B) := by
      apply smul_right_injective B (pow_ne_zero m hπ.ne_zero)
      change π ^ m • ((g.restrict f : B) * b) = π ^ m • (y : B)
      rw [← mul_smul_comm]
      exact congrArg Subtype.val he
    rw [he']
    exact y.property
  · intro hx
    let l : B →ₗ[R] A := (LinearMap.mulLeft R (x : B)).codRestrict A.toSubmodule hx
    refine ⟨(g.pairing 1).comp l, g.pairing.injective ?_⟩
    ext w
    rw [g.eval_restrict, g.product x w]
    rfl

/-- Transposing the inclusion in dual bases preserves each diagonal entry. -/
def conductorDiagonal [IsTorsionFree R B] (hπ : Irreducible π) (h : IsConductorExponent A π m)
    (s : Diagonal A.toSubmodule a) :
    Diagonal (conductor A) a :=
  Diagonal.ofMap g.restrict (g.restrict_injective hπ h) (g.range_restrict hπ h)
    s.ambient.dualBasis (s.inside.dualBasis.map g.pairing.symm) s.coeff (by
      intro i
      rw [Basis.map_apply]
      apply g.pairing.injective
      rw [map_smul, LinearEquiv.apply_symm_apply]
      apply s.inside.ext
      intro j
      rw [g.eval_restrict, s.diag, map_smul, Basis.dualBasis_apply_self,
        LinearMap.smul_apply, Basis.dualBasis_apply_self]
      split <;> simp_all only [mul_zero, smul_eq_mul, mul_one]) s.val

end Generator
end Ramification.DVR
