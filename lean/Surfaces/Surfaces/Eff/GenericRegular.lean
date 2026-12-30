/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.J2
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.Flat.Locus
import TauCeti.RingTheory.Flat.Localization

/-! # Descent of a nonempty regular open along integral extensions -/

public section

open PrimeSpectrum TauCeti.Excellence
open scoped nonZeroDivisors

namespace Surfaces.Eff

universe u

namespace FieldJ2

variable (R S : Type u) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]

@[expose] def GenericallyRegular : Prop :=
  ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ (⊥ : PrimeSpectrum R) ∈ U ∧ U ⊆ regularLocus R

private theorem generic_field : IsField (Localization.AtPrime (⊥ : Ideal R)) := by
  have eq : R⁰ = (⊥ : Ideal R).primeCompl := by
    ext x
    simp [mem_nonZeroDivisors_iff_ne_zero]
  have : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := by
    change IsLocalization R⁰ _
    rw [eq]
    infer_instance
  exact (IsFractionRing.toField R).toIsField

theorem of_open (op : IsOpen (regularLocus R)) : GenericallyRegular R := by
  refine ⟨_, op, ?_, Set.Subset.rfl⟩
  rw [mem_regularLocus]
  change IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal R))
  let _ := (generic_field R).toField
  infer_instance

variable [Algebra R S]

omit [IsDomain R] [IsDomain S] in
private theorem flat_open [IsNoetherianRing R] [Algebra.FiniteType R S] :
    IsOpen {q : PrimeSpectrum S | Module.Flat R (Localization.AtPrime q.asIdeal)} := by
  exact Module.isOpen_setOf_flat_localizedModule (R := R) (S := S) (M := S)

omit [IsDomain R] [IsDomain S] in
private theorem descend_at (q : PrimeSpectrum S) (reg : q ∈ regularLocus S)
    (flat : Module.Flat R (Localization.AtPrime q.asIdeal)) :
    comap (algebraMap R S) q ∈ regularLocus R := by
  let p := (comap (algebraMap R S) q).asIdeal
  let f := Localization.localRingHom p q.asIdeal (algebraMap R S) rfl
  have hf : f.Flat := (Localization.flat_localRingHom_iff _ _ rfl).mpr flat
  let _ := f.toAlgebra
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q.asIdeal) := hf
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q.asIdeal)) :=
    Localization.isLocalHom_localRingHom p q.asIdeal _ rfl
  rw [mem_regularLocus] at reg ⊢
  exact TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (R := Localization.AtPrime p)
    (S := Localization.AtPrime q.asIdeal)

theorem descend [Algebra.IsIntegral R S] (inj : Function.Injective (algebraMap R S))
    (reg : GenericallyRegular S)
    (op : IsOpen {q : PrimeSpectrum S | Module.Flat R (Localization.AtPrime q.asIdeal)}) :
    GenericallyRegular R := by
  obtain ⟨U, openU, mem, sub⟩ := reg
  have int : (algebraMap R S).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have cl := isClosedMap_comap_of_isIntegral _ int _ (openU.inter op).isClosed_compl
  refine ⟨_, cl.isOpen_compl, ?_, ?_⟩
  · rintro ⟨q, bad, eq⟩
    have e : q = ⊥ := PrimeSpectrum.ext (Ideal.eq_bot_of_under_eq_bot (R := R)
      (congrArg PrimeSpectrum.asIdeal eq))
    subst q
    refine bad ⟨mem, ?_⟩
    have bot : (⊥ : Ideal R) = Ideal.comap (algebraMap R S) ⊥ :=
      (congrArg PrimeSpectrum.asIdeal eq).symm
    exact (Localization.flat_localRingHom_iff _ _ bot).mp
      (RingHom.Flat.of_isField (generic_field R) _)
  · intro p hp
    obtain ⟨q, rfl⟩ := int.comap_surjective inj p
    have good := not_not.mp (fun bad ↦ hp ⟨q, bad, rfl⟩)
    exact descend_at R S q (sub good.1) good.2

theorem finite_descent [IsNoetherianRing R] [Module.Finite R S]
    (inj : Function.Injective (algebraMap R S)) (reg : GenericallyRegular S) :
    GenericallyRegular R :=
  descend R S inj reg (flat_open R S)

theorem flat_descent [Algebra.IsIntegral R S] [Module.Flat R S]
    (inj : Function.Injective (algebraMap R S)) (reg : GenericallyRegular S) :
    GenericallyRegular R := by
  apply descend R S inj reg
  convert isOpen_univ (X := PrimeSpectrum S) using 1
  exact Set.eq_univ_of_forall fun q ↦ Module.Flat.trans R S (Localization.AtPrime q.asIdeal)

end FieldJ2

end Surfaces.Eff
