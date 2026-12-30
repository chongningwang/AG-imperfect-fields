/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerCharts

/-! # Changing the lift of the constants across a square-zero ideal -/

@[expose] public section

open CategoryTheory Limits IsLocalRing

universe u

namespace Curves

/-- On a twist, a map to a first-order thickening can be adjusted to respect
a prescribed lift of the constants without changing the map on the special fibre. -/
def AdjustsConstants {K R : Type u} [Field K] [CommRing R] (c : K →+* R) : Prop :=
  ∀ (T : Type u) [CommRing T] [IsLocalRing T], maximalIdeal T ^ 2 = ⊥ →
    ∀ (u : R →+* T) (v : K →+* T), ∀ (_ : ∀ x, residue T (u (c x)) = residue T (v x)),
    ∃ w : R →+* T, w.comp c = v ∧ ∀ x, residue T (w x) = residue T (u x)

namespace AdjustsConstants

variable {k K R S T : Type u} [Field k] [Field K] [CommRing R] [CommRing S]
  [CommRing T] [IsLocalRing T]

theorem pow_eq {p : ℕ} [Fact p.Prime] [CharP T p] (hp : 2 ≤ p) (ht : maximalIdeal T ^ 2 = ⊥)
    {x y : T} (h : residue T x = residue T y) : x ^ p = y ^ p := by
  have : x - y ∈ maximalIdeal T := by rw [← ker_residue, RingHom.mem_ker, map_sub, h, sub_self]
  have hm := Ideal.pow_mem_pow this p
  have hz : (x - y) ^ p = 0 := (ht ▸ Ideal.pow_le_pow_right hp hm :
    (x - y) ^ p ∈ (⊥ : Ideal T))
  rw [sub_pow_char] at hz
  exact sub_eq_zero.mp hz

theorem pushout {p : ℕ} [Fact p.Prime] [CharP K p] (j : k →+* K)
    (hj : ∀ a, ∃ b, j a = b ^ p)
    {A B : CommRingCat.{u}} (a : CommRingCat.of k ⟶ A)
    (b : CommRingCat.of K ⟶ B) (i : A ⟶ B)
    (sq : IsPushout a (CommRingCat.ofHom j) i b) : AdjustsConstants b.hom := by
  intro T _ _ ht u v h
  let _ := v.toAlgebra
  have := charP_of_injective_algebraMap (algebraMap K T).injective p
  let U := CommRingCat.ofHom u
  let V := CommRingCat.ofHom v
  have hc : a ≫ i ≫ U = CommRingCat.ofHom j ≫ V := by
    rw [← Category.assoc, sq.w, Category.assoc]
    ext x
    change u (b (j x)) = v (j x)
    obtain ⟨z, hz⟩ := hj x
    rw [hz, map_pow, map_pow, map_pow]
    exact pow_eq (Fact.out : p.Prime).two_le ht (h z)
  let w := sq.desc (i ≫ U) V hc
  refine ⟨w.hom, congrArg CommRingCat.Hom.hom (sq.inr_desc _ _ hc), ?_⟩
  let r := CommRingCat.ofHom (residue T)
  have he : w ≫ r = U ≫ r := by
    apply sq.hom_ext
    · simp [w]
    · rw [← Category.assoc, show b ≫ w = V from sq.inr_desc _ _ hc]
      ext x
      exact (h x).symm
  exact fun x ↦ ConcreteCategory.congr_hom he x

theorem isUnit_of_residue {x y : T} (h : residue T x = residue T y) (hy : IsUnit y) :
    IsUnit x := by
  rw [← residue_ne_zero_iff_isUnit, h, residue_ne_zero_iff_isUnit]
  exact hy

theorem localization (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    {c : K →+* R} (h : AdjustsConstants c) :
    AdjustsConstants ((algebraMap R S).comp c) := by
  intro T _ _ ht u v hv
  obtain ⟨w, hw, he⟩ := h T ht (u.comp (algebraMap R S)) v hv
  have hu (m : M) : IsUnit (w m) :=
    isUnit_of_residue (he m) ((IsLocalization.map_units S m).map u)
  let f : S →+* T := IsLocalization.lift hu
  have hf : f.comp (algebraMap R S) = w := IsLocalization.lift_comp hu
  refine ⟨f, by rw [← RingHom.comp_assoc, hf, hw], ?_⟩
  suffices (residue T).comp f = (residue T).comp u from DFunLike.congr_fun this
  apply IsLocalization.ringHom_ext M
  rw [RingHom.comp_assoc, hf, RingHom.comp_assoc]
  exact RingHom.ext he

theorem twist {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e)
    {A B : CommRingCat.{u}} (a : CommRingCat.of k ⟶ A)
    (b : CommRingCat.of k ⟶ B) (i : A ⟶ B)
    (sq : IsPushout a (CommRingCat.ofHom (iterateFrobenius k p e)) i b) :
    AdjustsConstants b.hom := by
  apply pushout (p := p) _ _ a b i sq
  intro x
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  exact ⟨x ^ p ^ n, by rw [iterateFrobenius_def, pow_succ, pow_mul]⟩

end AdjustsConstants

end Curves
