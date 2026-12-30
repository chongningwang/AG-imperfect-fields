/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExceptionalSections
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.Length

/-! # Quadratic relations detected by the second layer of the maximal ideal -/

public section

open IsLocalRing Ideal RingTheory.Sequence TauCeti.IsRegularLocalRing

namespace Surfaces.Eff

namespace DoublePoint

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The homogeneous pieces of a regular local threefold count monomials. -/
theorem regular_layer [IsRegularLocalRing S] (dim : ringKrullDim S = 3) (n : ℕ) :
    Module.length S (PowerLayer (maximalIdeal S) n) = Nat.multichoose 3 n := by
  let m := maximalIdeal S
  obtain ⟨s, card, span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank m.fg_of_isNoetherianRing
  have hs : ofList s.toList = maximalIdeal S := by simpa [ofList] using span
  have len : s.toList.length ≤ (maximalIdeal S).spanFinrank := by simp [card, m]
  have three : s.toList.length = 3 := by
    rw [Finset.length_toList, card]
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)] at dim
    exact_mod_cast dim
  let K := ResidueField S
  let H := MvPolynomial.homogeneousSubmodule (Fin s.toList.length) K n
  let e := associatedGradedEquiv hs len
  let g : PowerLayer m n →ₛₗ[residue S] H :=
    { toFun := fun x ↦ ⟨e.symm (DirectSum.of m.GradedPiece n x),
        isHomogeneous_associatedGradedEquiv_symm_of hs len n x⟩
      map_add' := by intros; ext1; simp
      map_smul' := by
        intro a x
        apply Subtype.ext
        change e.symm (DirectSum.lof S ℕ m.GradedPiece n (a • x)) =
          residue S a • e.symm (DirectSum.lof S ℕ m.GradedPiece n x)
        rw [map_smul, ← IsScalarTower.algebraMap_smul K, map_smul]
        rfl }
  have bij : Function.Bijective g := by
    constructor
    · intro x y eq
      exact DirectSum.of_injective n (e.symm.injective (congrArg Subtype.val eq))
    · rintro ⟨P, hp⟩
      obtain ⟨x, hx⟩ := (isHomogeneous_iff_associatedGradedEquiv_mem_range hs len n P).mp hp
      exact ⟨x, Subtype.ext (e.symm_apply_eq.mpr hx)⟩
  have : RingHomSurjective (residue S) := ⟨residue_surjective⟩
  rw [g.length_eq_of_bijective bij, Module.length_eq_finrank]
  unfold H
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, three]

private theorem layer_sum (I : Ideal R) (n : ℕ) :
    Module.length R (R ⧸ I ^ (n + 1)) =
      Module.length R (PowerLayer I n) + Module.length R (R ⧸ I ^ n) :=
  TauCeti.length_quotient_eq_length_quotient_comap_subtype_add (Ideal.pow_le_pow_right
    (Nat.le_succ n))

private theorem quotient_length {I : Ideal R} {J : Ideal S} (e : (R ⧸ I) ≃+* (S ⧸ J)) :
    Module.length R (R ⧸ I) = Module.length S (S ⧸ J) := by
  rw [Module.length_eq_of_surjective (R := R ⧸ I) Ideal.Quotient.mk_surjective,
    Module.length_eq_of_surjective (S := S) (R := S ⧸ J) Ideal.Quotient.mk_surjective]
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let g : (R ⧸ I) →ₛₗ[e.toRingHom] (S ⧸ J) :=
    { e.toAddEquiv.toAddMonoidHom with map_smul' := fun a x ↦ map_mul e a x }
  exact g.length_eq_of_bijective e.bijective

/-- A cubic relation preserves the first two nonconstant layers, which is
impossible when the second layer at the given point has length five. -/
theorem not_cubic {A : Type*} [CommRing A] [IsLocalRing A]
    (I : Ideal R) [I.IsMaximal] [Algebra R A] [IsLocalization.AtPrime A I]
    [IsRegularLocalRing S] (dim : ringKrullDim S = 3)
    (g : S →+* A) (surj : Function.Surjective g)
    (five : Module.length R (PowerLayer I 2) = 5) :
    ¬ RingHom.ker g ≤ maximalIdeal S ^ 3 := by
  intro cubic
  have same (n : ℕ) (le : n ≤ 3) :
      Module.length R (R ⧸ I ^ n) = Module.length S (S ⧸ maximalIdeal S ^ n) := by
    rw [quotient_length (IsLocalization.AtPrime.equivQuotMaximalIdealPow I A n).toRingEquiv,
      ← map_maximalIdeal_of_surjective g surj, ← Ideal.map_pow,
      Ideal.length_quotient_map_of_surjective _ surj,
      sup_eq_left.mpr (cubic.trans (Ideal.pow_le_pow_right le))]
  have square : Module.length S (S ⧸ maximalIdeal S ^ 2) = 4 := by
    rw [layer_sum _ 1, regular_layer dim, pow_one, Ideal.length_quotient_eq_one]
    norm_num [Nat.multichoose]
  have bad := same 3 le_rfl
  rw [layer_sum I 2, layer_sum (maximalIdeal S) 2, five, regular_layer dim,
    same 2 (by decide), square] at bad
  norm_num [Nat.multichoose] at bad

end DoublePoint
end Surfaces.Eff
