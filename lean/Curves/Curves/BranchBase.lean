/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.BranchCompletion
public import Curves.SourceDifferent
public import Curves.CompletedIso
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! # Compatibility of branch completions with scalars -/

@[expose] public section
noncomputable section

open IsLocalRing IsDedekindDomain AdicCompletion
open scoped AdicCompletionExtension

namespace Curves

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem completionIntegersEquiv_of (r : R) :
    completionIntegersEquiv K v (of v.asIdeal R r) =
      algebraMap R (v.adicCompletionIntegers K) r := by
  unfold completionIntegersEquiv
  dsimp only [RingEquiv.trans_apply, RingEquiv.ofBijective_apply, AlgEquiv.coe_toRingEquiv]
  rw [mapₐ_of]
  exact (ofAlgEquiv _).symm_apply_apply _

theorem branchCompletionEquiv_of (T : Type*) [CommRing T] [Algebra R T]
    [IsLocalization.AtPrime T v.asIdeal] [IsLocalRing T] (r : R) :
    branchCompletionEquiv K v T (of (maximalIdeal T) T (algebraMap R T r)) =
      algebraMap R (v.adicCompletionIntegers K) r := by
  rw [← equivMaximalIdealOfAtPrime_of v.asIdeal T r]
  exact (congrArg (completionIntegersEquiv K v)
    ((equivMaximalIdealOfAtPrime v.asIdeal T).symm_apply_apply _)).trans
      (completionIntegersEquiv_of K v r)

/-- Two local homomorphisms out of a completed valuation ring agree if they agree
on the dense subring. -/
theorem completion_ext {T : Type*} [CommRing T] [IsLocalRing T]
    [IsHausdorff (maximalIdeal T) T] (f g : v.adicCompletionIntegers K →+* T)
    [IsLocalHom f] [IsLocalHom g]
    (h : ∀ r, f (algebraMap R (v.adicCompletionIntegers K) r) =
      g (algebraMap R (v.adicCompletionIntegers K) r)) : f = g := by
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' (maximalIdeal T)
  intro n x
  obtain ⟨r, hr⟩ := v.exists_valued_sub_le x n
  let a := algebraMap R (v.adicCompletionIntegers K) r
  have hx : x - a ∈ maximalIdeal (v.adicCompletionIntegers K) ^ n :=
    v.mem_maximalIdeal_pow_iff.mpr hr
  have H (s : v.adicCompletionIntegers K →+* T) [IsLocalHom s] :
      Ideal.Quotient.mk (maximalIdeal T ^ n) (s x) = Ideal.Quotient.mk _ (s a) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    exact ((Ideal.pow_right_mono (map_maximalIdeal_le s) n).trans'
      (le_of_eq (Ideal.map_pow s _ n))) (Ideal.mem_map_of_mem s hx)
  exact (H f).trans ((congrArg (Ideal.Quotient.mk _) (h r)).trans (H g).symm)

/-- A compatible isomorphism of valuation rings extends over the base fraction field. -/
def fractionIso {A F B C E L : Type*} [CommRing A] [Field F] [CommRing B] [CommRing C]
    [Field E] [Field L] [Algebra A F] [IsFractionRing A F] [Algebra B E] [IsFractionRing B E]
    [Algebra C L] [IsFractionRing C L] [Algebra A B] [Algebra A C] [Algebra A E] [Algebra A L]
    [Algebra F E] [Algebra F L] [IsScalarTower A F E] [IsScalarTower A F L]
    [IsScalarTower A B E] [IsScalarTower A C L] (e : B ≃+* C)
    (h : ∀ a, e (algebraMap A B a) = algebraMap A C a) : E ≃ₐ[F] L := by
  let j : E ≃+* L := IsFractionRing.ringEquivOfRingEquiv e
  have H : j.toRingHom.comp (algebraMap F E) = algebraMap F L := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro a
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A C L]
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap e _).trans
      (congrArg (algebraMap C L) (h a))
  exact { j with commutes' := fun a ↦ DFunLike.congr_fun H a }

/-- A comparison of completed branch rings over the original base extends to
an isomorphism of the completed fields over the completed base field. -/
def branchFieldIso {B C : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
    [CommRing C] [IsDedekindDomain C] [Algebra R C]
    {L M : Type*} [Field L] [Field M] [Algebra K L] [Algebra K M]
    [Algebra R L] [Algebra R M] [IsScalarTower R K L] [IsScalarTower R K M]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
    [Algebra C M] [IsFractionRing C M] [IsScalarTower R C M]
    (w : HeightOneSpectrum B) (u : HeightOneSpectrum C)
    [w.asIdeal.LiesOver v.asIdeal] [u.asIdeal.LiesOver v.asIdeal]
    (e : w.adicCompletionIntegers L ≃+* u.adicCompletionIntegers M)
    (he : ∀ r : R, e (algebraMap B (w.adicCompletionIntegers L) (algebraMap R B r)) =
      algebraMap C (u.adicCompletionIntegers M) (algebraMap R C r)) :
    w.adicCompletion L ≃ₐ[v.adicCompletion K] u.adicCompletion M := by
  let O := v.adicCompletionIntegers K
  let S := w.adicCompletionIntegers L
  let T := u.adicCompletionIntegers M
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  have h : e.toRingHom.comp (algebraMap O S) = algebraMap O T := by
    apply completion_ext K v
    intro r
    dsimp only [RingHom.comp_apply, O, S, T]
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
      HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
      HeightOneSpectrum.adicCompletionIntegersExtension_algebraMap,
      HeightOneSpectrum.adicCompletionIntegersExtension_algebraMap]
    exact he r
  exact fractionIso (A := O) e (fun r ↦ DFunLike.congr_fun h r)

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Cover

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

/-- Pullback on stalks is the action through the integral closure. -/
theorem branch_stalk_action (x : X) :
    let _ := localAction f (f x)
    let A := Y.presheaf.stalk (f x)
    let B := integralClosure A X.functionField
    let T := X.presheaf.stalk x
    ∀ [Algebra B T], IsScalarTower B T X.functionField →
      ∀ a : A, algebraMap B T (algebraMap A B a) = f.stalkMap x a := by
  intro _ A B T _ _ a
  apply IsFractionRing.injective T X.functionField
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact f.functionFieldMap_algebraMap_stalk x a

end Cover

namespace Modification

theorem completedIso_of {X Y : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsIso f]
    (x : X) (b : Y.presheaf.stalk (f x)) :
    completedIso k f x (of _ _ b) = of _ _ (f.stalkMap x b) := by
  unfold completedIso
  exact congrₐ_of _ _ b

end Modification

end Curves
