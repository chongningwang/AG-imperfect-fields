/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.LocalLattice
public import Mathlib.RingTheory.Localization.AtPrime.Extension

/-! # Localizing at a branch of a finite cover -/

@[expose] public section
noncomputable section

open IsLocalRing

namespace Curves

variable {S B T : Type*} [CommRing S] [CommRing B]
  [CommRing T] [IsLocalRing T] [Algebra B T]

/-- Passing from a maximal ideal to its local ring preserves its residue field. -/
theorem inertiaDeg_localization (w : Ideal B) [w.IsMaximal] [IsLocalization.AtPrime T w] :
    (maximalIdeal T).inertiaDeg B = 1 := by
  have := IsLocalization.AtPrime.liesOver_maximalIdeal T w
  rw [Ideal.inertiaDeg_eq_of_isMaximal w]
  apply Module.finrank_of_bijective_algebraMap
  convert (IsLocalization.AtPrime.equivQuotMaximalIdeal w T).bijective using 1
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.algebraMap_mk_of_liesOver _ _ _

variable [Algebra S B] [Algebra S T] [IsDomain S]

omit [Algebra B T] in
/-- If a point of `Spec S` survives localization in `B`, its stalk is the localization
of `B` at the corresponding prime. -/
theorem exists_branchLocalization (M : Submonoid S) [IsLocalization M B]
    (w : Ideal B) [w.IsPrime] [IsLocalization.AtPrime T (w.under S)] :
    ∃ _ : Algebra B T, IsScalarTower S B T ∧ IsLocalization.AtPrime T w := by
  let p := w.under S
  have hu (s : M) : IsUnit (algebraMap S T s.val) := by
    have h : s.val ∉ p := fun hs ↦ Ideal.IsPrime.ne_top' <|
      Ideal.eq_top_of_isUnit_mem w (show algebraMap S B s.val ∈ w from hs)
        (IsLocalization.map_units B s)
    exact IsLocalization.map_units T (⟨s.val, h⟩ : p.primeCompl)
  let i : B →+* T := IsLocalization.lift hu
  let _ := i.toAlgebra
  have hi : IsScalarTower S B T :=
    .of_algebraMap_eq fun s ↦ (IsLocalization.lift_eq hu s).symm
  have hinj : Function.Injective i := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro x y
    have h := IsLocalization.injective T p.primeCompl_le_nonZeroDivisors
    exact ⟨fun e ↦ by rw [← IsLocalization.lift_eq (S := B) hu x, e, IsLocalization.lift_eq],
      fun e ↦ congrArg _ (h e)⟩
  have he : w = (maximalIdeal T).under B := by
    have := IsLocalization.AtPrime.liesOver_maximalIdeal T p
    apply (Function.LeftInverse.injective (IsLocalization.map_under M B))
    rw [Ideal.under_under]
    exact this.over
  refine ⟨inferInstance, hi, ?_⟩
  constructor
  constructor
  · intro b
    have h := b.property
    change b.val ∉ w at h
    exact of_not_not fun hn ↦ h (he.ge hn)
  · intro z
    obtain ⟨⟨x, s⟩, h⟩ := IsLocalization.surj p.primeCompl z
    refine ⟨⟨algebraMap S B x, ⟨algebraMap S B s.val, s.property⟩⟩, ?_⟩
    simpa only [IsScalarTower.algebraMap_apply S B T] using h
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩

omit [IsLocalRing T] in
/-- Compatibility of the lifted map with a second algebra structure can be tested
before localizing. -/
theorem tower_of_localization {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra R B] [Algebra R T] [Algebra A B] [Algebra A T]
    [IsScalarTower R A B] [IsScalarTower R A T] [IsScalarTower R B T]
    (P : Submonoid R) [IsLocalization P A] : IsScalarTower A B T := by
  apply IsScalarTower.of_algebraMap_eq'
  apply IsLocalization.ringHom_ext P
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq,
    ← IsScalarTower.algebraMap_eq]

section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R S] [Algebra R A]
  [Algebra R B] [Algebra A B] [IsScalarTower R S B] [IsScalarTower R A B]
  [IsLocalRing A] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime A p]
  [IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) B]

omit [IsDomain S] in
/-- Contraction and extension identify the two fibers under localization on the base. -/
def localPrimesEquiv : (maximalIdeal A).primesOver B ≃ p.primesOver S where
  toFun w := ⟨w.val.under S, Ideal.IsPrime.under _ _,
    IsLocalization.AtPrime.liesOver_comap_of_liesOver p A w.val⟩
  invFun q := ⟨q.val.map (algebraMap S B),
    IsLocalization.AtPrime.isPrime_map_of_liesOver S p B q.val,
    IsLocalization.AtPrime.liesOver_map_of_liesOver p A B q.val⟩
  left_inv w := Subtype.ext (IsLocalization.map_under
    (Algebra.algebraMapSubmonoid S p.primeCompl) B w.val)
  right_inv q := Subtype.ext (IsLocalization.under_map_of_isPrime_disjoint _ B
    q.property.1 (Ideal.disjoint_primeCompl_of_liesOver q.val p))

end

end Curves
