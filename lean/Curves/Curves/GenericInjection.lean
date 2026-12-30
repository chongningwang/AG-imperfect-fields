/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GenericLayer
public import Curves.StalkPushout
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Injectivity into the generic stalk after a bounded change of constants -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing TauCeti.AlgebraicGeometry.Scheme
open scoped nonZeroDivisors

universe u

namespace Curves.GenericFiltration

theorem regular_of_power {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Module.IsTorsionFree R S] {q : ℕ} (hq : 0 < q)
    (h : HasPowers q (algebraMap R S)) {b : S} (hb : ¬ IsNilpotent b) : b ∈ S⁰ := by
  obtain ⟨a, ha⟩ := h b
  have hn : a ≠ 0 := fun e ↦ hb ⟨q, by rw [← ha, e, map_zero]⟩
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  have hz : a • x = 0 := by
    rw [Algebra.smul_def, ha, ← Nat.sub_add_cancel hq, pow_succ, mul_assoc, hx, mul_zero]
  exact (smul_eq_zero.mp hz).resolve_left hn

variable (T : Scheme.{u}) [IrreducibleSpace T] (x : T)

theorem injective_of_regular (h : ∀ b : T.presheaf.stalk x, ¬ IsNilpotent b →
    b ∈ (T.presheaf.stalk x)⁰) : Function.Injective (toGeneric T x) := by
  let _ := (toGeneric T x).toAlgebra
  have := isLocalization_stalkSpecializes (genericPoint_specializes x)
  let P := (maximalIdeal (genericRing T)).comap (toGeneric T x)
  suffices hp : P.primeCompl ≤ (T.presheaf.stalk x)⁰ from
    IsLocalization.injective (genericRing T) hp
  intro b hb
  exact h b fun hn ↦ hb (show toGeneric T x b ∈ maximalIdeal (genericRing T) by
    rw [← radical_eq, mem_nilradical]
    exact hn.map _)

theorem contracted_one_eq (hi : Function.Injective (toGeneric T x)) :
    contracted T x 1 = nilradical (T.presheaf.stalk x) := by
  ext a
  rw [contracted_one, mem_nilradical]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hi (by rw [map_pow, hj, map_zero])⟩, fun h ↦ h.map _⟩

end Curves.GenericFiltration

namespace Curves.ConstantExtension

open GenericFiltration

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
  {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))

theorem generic_injective (x : base k K C) :
    letI := irreducible k K C hK
    Function.Injective (toGeneric (base k K C) x) := by
  have := irreducible k K C hK
  let f := projection k K C
  let _ := (f.stalkMap x).hom.toAlgebra
  have : Flat f := MorphismProperty.of_isPullback (square k K C).flip inferInstance
  have : Module.Flat (C.presheaf.stalk (f x)) ((base k K C).presheaf.stalk x) :=
    Flat.stalkMap f _
  exact injective_of_regular _ _ fun _ ↦ regular_of_power (R := C.presheaf.stalk (f x))
    (pow_pos (expChar_pos k p) e) (projection_powers k K C hK x)

end Curves.ConstantExtension
