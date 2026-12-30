/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors, The Ramification contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Descent of powers along a change of constants and a finite modification

The argument for height one in Surfaces.Red.Frobenius works for any iterate of Frobenius.
The fraction and normalization steps only require positivity of the exponent.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

universe u

namespace Curves

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Every q-th power in the target of a ring homomorphism belongs to its image. -/
def HasPowers (q : ℕ) (f : A →+* B) : Prop := ∀ b, ∃ a, f a = b ^ q

namespace HasPowers

/-- Membership in a prime ideal is determined by the contraction. -/
theorem comap_injective {q : ℕ} (hq : 0 < q) {f : A →+* B} (h : HasPowers q f) :
    Function.Injective (PrimeSpectrum.comap f) := by
  intro P Q he
  apply PrimeSpectrum.ext
  ext b
  obtain ⟨a, ha⟩ := h b
  rw [← P.isPrime.pow_mem_iff_mem q hq, ← Q.isPrime.pow_mem_iff_mem q hq, ← ha]
  change a ∈ (PrimeSpectrum.comap f P).asIdeal ↔ a ∈ (PrimeSpectrum.comap f Q).asIdeal
  rw [he]

section Normalization

variable [Algebra A B]
  {F L : Type*} [Field F] [Field L] [Algebra A F] [IsFractionRing A F]
  [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]
  (j : F →ₐ[A] L) {p : ℕ}

omit [IsFractionRing A F] in
/-- Power containment passes to fractions. -/
theorem fraction (h : HasPowers p (algebraMap A B)) (z : L) : ∃ y, j y = z ^ p := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B z
  obtain ⟨u, hu⟩ := h a
  obtain ⟨v, hv⟩ := h b
  refine ⟨algebraMap A F u / algebraMap A F v, ?_⟩
  rw [map_div₀, j.commutes, j.commutes, IsScalarTower.algebraMap_apply A B L,
    IsScalarTower.algebraMap_apply A B L, hu, hv, map_pow, map_pow, div_pow]

/-- Normality downstairs puts the descended p-th power in the ring itself. -/
theorem descend_integral [IsIntegrallyClosed A] (z : L) (hz : IsIntegral A z)
    (power : ∃ y, j y = z ^ p) : ∃ a, algebraMap A L a = z ^ p := by
  obtain ⟨y, hy⟩ := power
  have hi : IsIntegral A y := (isIntegral_algHom_iff j j.injective).mp (hy.symm ▸ hz.pow p)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨a, by rw [← j.commutes, ha, hy]⟩

/-- A positive exponent automatically makes the extension integral. -/
theorem integral (hp : 0 < p) (h : HasPowers p (algebraMap A B)) :
    Algebra.IsIntegral A B := by
  constructor
  intro b
  obtain ⟨a, ha⟩ := h b
  exact IsIntegral.of_pow hp (ha ▸ (isIntegral_algebraMap (R := A) (A := B) (x := a)))

include j in
/-- If A is normal and every p-th power in B comes from A, the same holds for the
integral closure of B in its fraction field. -/
theorem normalization [IsIntegrallyClosed A] (hp : 0 < p)
    (h : HasPowers p (algebraMap A B)) (z : L) (hz : IsIntegral B z) :
    ∃ a, algebraMap A L a = z ^ p := by
  have := h.integral hp
  exact descend_integral j z (isIntegral_trans z hz) (fraction j h z)

end Normalization

/-- Apply normality of A to integral elements of a birational overring of B. -/
theorem overring {p : ℕ} {A B C L : Type u} [CommRing A] [CommRing B] [CommRing C]
    [IsDomain A] [IsIntegrallyClosed A] [Field L] [Algebra B L] [IsFractionRing B L]
    (f : A →+* B) (g : B →+* C) (σ : C →+* L) (hs : Function.Injective σ)
    (comm : ∀ b, σ (g b) = algebraMap B L b) (inj : Function.Injective f)
    (integral : g.IsIntegral) (hp : 0 < p) (height : HasPowers p f) :
    HasPowers p (g.comp f) := by
  let _ := f.toAlgebra
  let _ := ((algebraMap B L).comp f).toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hi : Function.Injective (algebraMap A L) :=
    (IsFractionRing.injective B L).comp inj
  let j : FractionRing A →ₐ[A] L :=
    { IsFractionRing.lift hi with commutes' := IsFractionRing.lift_algebraMap hi }
  intro c
  have int : _root_.IsIntegral B (σ c) := by
    obtain ⟨q, hq, eq⟩ := integral c
    refine ⟨q, hq, ?_⟩
    rw [← RingHom.ext (f := σ.comp g) comm, ← Polynomial.hom_eval₂, eq, map_zero]
  obtain ⟨a, ha⟩ := normalization j hp height (σ c) int
  exact ⟨a, hs (by rw [RingHom.comp_apply, comm, map_pow]; exact ha)⟩

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p e : ℕ} [ExpChar k p]

theorem root_map (ht : HasPowers (p ^ e) (algebraMap k K)) :
    ∃ d : K →+* k, ∀ x, algebraMap k K (d x) = x ^ p ^ e := by
  choose r hr using ht
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have inj := (algebraMap k K).injective
  exact ⟨{ toFun := r
           map_zero' := inj (by rw [hr, zero_pow (pow_pos (expChar_pos k p) e).ne', map_zero])
           map_one' := inj (by rw [hr, one_pow, map_one])
           map_add' := fun a b ↦ inj (by rw [map_add, hr, hr, hr, add_pow_expChar_pow])
           map_mul' := fun a b ↦ inj (by rw [map_mul, hr, hr, hr, mul_pow]) }, hr⟩

theorem pushout (ht : HasPowers (p ^ e) (algebraMap k K))
    {A B : CommRingCat.{u}} (a : CommRingCat.of k ⟶ A)
    (b : CommRingCat.of K ⟶ B) (i : A ⟶ B)
    (sq : IsPushout a (CommRingCat.ofHom (algebraMap k K)) i b) :
    HasPowers (p ^ e) i.hom := by
  intro z
  rcases subsingleton_or_nontrivial B with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nontrivial A := i.hom.domain_nontrivial
  let _ : Algebra k A := a.hom.toAlgebra
  let _ : Algebra K B := b.hom.toAlgebra
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have := expChar_of_injective_algebraMap (algebraMap k A).injective p
  have := expChar_of_injective_algebraMap (algebraMap K B).injective p
  obtain ⟨d, hd⟩ := root_map ht
  let F := CommRingCat.ofHom (iterateFrobenius A p e)
  let G := CommRingCat.ofHom (iterateFrobenius B p e)
  let r := CommRingCat.ofHom d ≫ a
  have comm : a ≫ F = CommRingCat.ofHom (algebraMap k K) ≫ r := by
    ext x
    have eqd : d (algebraMap k K x) = x ^ p ^ e :=
      (algebraMap k K).injective (by rw [hd, map_pow])
    change a.hom x ^ p ^ e = a.hom (d (algebraMap k K x))
    rw [eqd, map_pow]
  have eq : sq.desc F r comm ≫ i = G := by
    apply sq.hom_ext
    · rw [sq.inl_desc_assoc]
      ext x
      exact map_pow i.hom x (p ^ e)
    · rw [sq.inr_desc_assoc, show r = _ from rfl, Category.assoc, sq.w]
      ext x
      change b.hom (algebraMap k K (d x)) = b.hom x ^ p ^ e
      rw [hd, map_pow]
  exact ⟨sq.desc F r comm z, congr($eq z)⟩

end HasPowers

end Curves
