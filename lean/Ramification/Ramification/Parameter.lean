/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.AdicCompletion.Topology
public import TauCeti.RingTheory.PowerSeries.AdicComplete
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Power series parameters for finite-colength subalgebras -/

@[expose] public section
noncomputable section

open Module IsLocalRing IsDiscreteValuationRing PowerSeries

namespace Ramification.Normalization

variable (k : Type*) [Field k] {B : Type*} [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra k B]

/-- A parameter in the maximal ideal defines a power series evaluation. -/
theorem exists_parameter [IsAdicComplete (maximalIdeal B) B] {x : B}
    (hx : x ∈ maximalIdeal B) : ∃ f : k⟦X⟧ →ₐ[k] B, f X = x := by
  let _ : WithIdeal k := ⟨⊥⟩
  let _ : WithIdeal B := ⟨maximalIdeal B⟩
  have : DiscreteTopology k := is_bot_adic_iff.mp rfl
  have : ContinuousSMul k B := continuousSMul_of_algebraMap _ _ continuous_of_discreteTopology
  have had : IsAdic (maximalIdeal B) := rfl
  obtain ⟨_, _⟩ := had.isAdicComplete_iff.mp inferInstance
  have he : HasEval x := WithIdeal.isTopologicallyNilpotent_of_mem hx
  refine ⟨PowerSeries.aeval he, ?_⟩
  rw [PowerSeries.coe_aeval, PowerSeries.eval₂_X]

variable {k} (A : Subalgebra k B)

/-- The kernel of the action of the subalgebra on the finite quotient contains a
nonzero element, so the conductor contains a power of every uniformizer. -/
theorem exists_conductor [FiniteDimensional k (B ⧸ A.toSubmodule)] {t : B} (ht : Irreducible t) :
    ∃ n : ℕ, ∀ b : B, t ^ n * b ∈ A := by
  let U := A.toSubmodule
  let g : A →ₗ[k] Module.End k (B ⧸ U) :=
    { toFun := fun a ↦ U.mapQ U (LinearMap.mulLeft k (a : B))
        (fun _ hy ↦ A.mul_mem a.property hy)
      map_add' := fun a b ↦ by
        apply LinearMap.ext
        intro z
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U z
        change U.mkQ (((a : B) + b) * y) = U.mkQ (a * y) + U.mkQ (b * y)
        rw [add_mul, map_add]
      map_smul' := fun c a ↦ by
        apply LinearMap.ext
        intro z
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U z
        change U.mkQ ((c • (a : B)) * y) = c • U.mkQ ((a : B) * y)
        rw [smul_mul_assoc, map_smul] }
  have hn : LinearMap.ker g ≠ ⊥ := by
    intro h
    have : Module.Finite k U := Module.Finite.of_injective g (LinearMap.ker_eq_bot.mp h)
    have := Module.Finite.of_submodule_quotient U
    obtain ⟨b, hb⟩ := LinearMap.surjective_of_injective
      (f := LinearMap.mulLeft k t) (fun _ _ hxy ↦ mul_left_cancel₀ ht.ne_zero hxy) 1
    exact ht.not_isUnit (IsUnit.of_mul_eq_one b hb)
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨n, u, hu⟩ := eq_unit_mul_pow_irreducible
    (show (a : B) ≠ 0 from fun h ↦ hne (Subtype.ext h)) ht
  refine ⟨n, fun b ↦ ?_⟩
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp ha) (U.mkQ (↑u⁻¹ * b))
  have hc : (a : B) * (↑u⁻¹ * b) ∈ A := (Submodule.Quotient.mk_eq_zero U).mp h
  rwa [hu, mul_comm (u : B), mul_assoc, ← mul_assoc (u : B), u.mul_inv, one_mul] at hc

/-- The conductor bound puts the whole power series ring in the subalgebra as
soon as the image of the variable belongs to it. -/
theorem parameter_mem [FiniteDimensional k (B ⧸ A.toSubmodule)] {t : B} (ht : Irreducible t)
    {q : ℕ} (hq : 0 < q) (ha : t ^ q ∈ A) (f : k⟦X⟧ →ₐ[k] B) (hf : f X = t ^ q)
    (p : k⟦X⟧) : f p ∈ A := by
  obtain ⟨n, hn⟩ := exists_conductor A ht
  suffices ∀ j : ℕ, ∀ g : k⟦X⟧, ∃ a ∈ A, ∃ b : B, f g = a + (t ^ q) ^ j * b by
    obtain ⟨a, h, b, he⟩ := this n p
    rw [he, ← pow_mul]
    refine A.add_mem h ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left n hq)
    rw [hd, pow_add, mul_assoc]
    exact hn _
  intro j
  induction j with
  | zero => exact fun g ↦ ⟨0, A.zero_mem, f g, by simp⟩
  | succ j ih =>
    intro g
    let c := constantCoeff g
    obtain ⟨g', hg'⟩ := X_dvd_iff.mpr (show constantCoeff (g - algebraMap k k⟦X⟧ c) = 0 by
      simp [c])
    obtain ⟨a, h, b, he⟩ := ih g'
    refine ⟨t ^ q * a + algebraMap k B c, A.add_mem (A.mul_mem ha h) (A.algebraMap_mem c), b, ?_⟩
    rw [sub_eq_iff_eq_add.mp hg', map_add, map_mul, hf, f.commutes, he, mul_add,
      pow_succ', mul_assoc (t ^ q) ((t ^ q) ^ j), add_right_comm]

end Ramification.Normalization
