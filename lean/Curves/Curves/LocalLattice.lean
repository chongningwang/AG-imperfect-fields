/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Localization.BaseChange

/-! # Localization of the integral lattice inside a fixed field -/

@[expose] public section
noncomputable section

namespace Curves

variable {R S A L : Type*} [CommRing R] [CommRing S] [CommRing A] [Field L]
    [Algebra R S] [Algebra R A] [Algebra R L] [Algebra A L] [Algebra S L]
    [IsScalarTower R A L] [IsScalarTower R S L] [IsIntegralClosure S R L]

/-- The integral closure over a localization is the localization of the integral closure,
with both rings embedded in the same field. -/
theorem exists_localLatticeMap (P : Submonoid R) [IsLocalization P A] :
    ∃ i : S →ₐ[R] integralClosure A L, (∀ s, (i s).val = algebraMap S L s) ∧
      IsLocalizedModule P i.toLinearMap := by
  let i : S →ₐ[R] integralClosure A L :=
    (IsScalarTower.toAlgHom R S L).codRestrict
      ((integralClosure A L).restrictScalars R)
      (fun s ↦ show IsIntegral A (algebraMap S L s) from
        ((IsIntegralClosure.isIntegral_iff (A := S) (R := R)).mpr ⟨s, rfl⟩).tower_top)
  refine ⟨i, fun _ ↦ rfl, ?_⟩
  constructor
  · intro p
    convert (IsLocalization.map_units A p).map (Algebra.lsmul R R (integralClosure A L)) using 1
    apply LinearMap.ext
    intro x
    exact (IsScalarTower.algebraMap_smul A p.val x).symm
  · intro y
    obtain ⟨p, hp⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P y.val
      (show IsIntegral A y.val from y.property)
    obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp hp
    exact ⟨⟨s, p⟩, Subtype.ext hs.symm⟩
  · intro x y h
    have he : x = y := IsIntegralClosure.algebraMap_injective S R L
      (congrArg Subtype.val h)
    exact ⟨1, by rw [he]⟩

/-- Localizing an integral closure at the base gives the integral closure over the
localized ring. The comparison sends every integral element to the same field element. -/
theorem exists_localLatticeEquiv (P : Submonoid R) [IsLocalization P A]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {g : S →ₗ[R] M} (hg : IsBaseChange A g) :
    ∃ e : M ≃ₗ[A] integralClosure A L, ∀ s, (e (g s)).val = algebraMap S L s := by
  obtain ⟨i, he, hi⟩ := exists_localLatticeMap (S := S) (A := A) (L := L) P
  let h := (isLocalizedModule_iff_isBaseChange P A i.toLinearMap).mp hi
  refine ⟨hg.equiv.symm.trans h.equiv, fun s ↦ ?_⟩
  rw [LinearEquiv.trans_apply, hg.equiv_symm_apply, h.equiv_tmul, one_smul]
  exact he s

end Curves
