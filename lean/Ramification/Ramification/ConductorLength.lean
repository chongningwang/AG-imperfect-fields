/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Conductor

/-! # Reflected Smith orders and the conductor quotient -/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing

namespace Ramification.DVR

variable {R B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing B] [Algebra R B] {A : Subalgebra R B} {n : ℕ} {a : Fin n → ℕ}
  {π : R} {m : ℕ}

/-- The conductor quotient, realized as the image of the conductor in A/πᵐB. -/
def defect (A : Subalgebra R B) (π : R) (m : ℕ) :=
  (conductor A).map (powerLattice A π m).mkQ

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem defect_zero_iff (h : IsConductorExponent A π m) :
    Module.length R (defect A π m) = 0 ↔ conductor A = powerLattice A π m := by
  rw [Module.length_eq_zero_iff, Submodule.subsingleton_iff_eq_bot, defect, eq_bot_iff,
    Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
  exact ⟨fun he ↦ le_antisymm he (power_le_conductor h), fun he ↦ he.le⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem length_power (h : IsConductorExponent A π m) :
    Module.length R (A ⧸ powerLattice A π m) =
      Module.length R (defect A π m) + Module.length R (A ⧸ conductor A) := by
  let D := defect A π m
  rw [Module.length_eq_add_of_exact D.subtype D.mkQ D.subtype_injective
    D.mkQ_surjective (LinearMap.exact_subtype_mkQ D)]
  exact congrArg (Module.length R D + ·)
    (Submodule.quotientQuotientEquivQuotient _ _ (power_le_conductor h)).length_eq

namespace Diagonal

variable (s : Diagonal A.toSubmodule a) (hπ : Irreducible π) (h : IsConductorExponent A π m)

include s hπ h in
theorem max_eq : Finset.univ.sup a = m := (s.conductorExponent hπ).unique h

include s hπ h in
theorem le_exponent (i : Fin n) : a i ≤ m :=
  (Finset.le_sup (f := a) (Finset.mem_univ i)).trans_eq (s.max_eq hπ h)

include s hπ h in
theorem reflected [IsTorsionFree R B] :
    Nonempty (Diagonal (powerLattice A π m) (fun i ↦ m - a i.rev)) := by
  have hd (i : Fin n) : s.coeff i ∣ π ^ m := by
    rw [← addVal_le_iff_dvd, s.val, hπ.addVal_pow]
    exact_mod_cast s.le_exponent hπ h i
  choose d hd using hd
  let f : B →ₗ[R] A := (π ^ m • (LinearMap.id : B →ₗ[R] B)).codRestrict A.toSubmodule h.1
  have hf : Function.Injective f := fun _ _ he ↦
    smul_right_injective B (pow_ne_zero m hπ.ne_zero) (congrArg Subtype.val he)
  have he : LinearMap.range f = powerLattice A π m := by
    ext x
    rw [mem_powerLattice, LinearMap.mem_range]
    exact exists_congr fun _ ↦ Subtype.ext_iff
  refine ⟨ofMap f hf he (s.ambient.reindex Fin.revPerm) (s.inside.reindex Fin.revPerm)
    (fun i ↦ d i.rev) ?_ ?_⟩
  · intro i
    rw [Basis.reindex_apply, Basis.reindex_apply]
    apply Subtype.ext
    change π ^ m • s.ambient i.rev = d i.rev • (s.inside i.rev : B)
    rw [s.diag, hd i.rev, mul_comm, mul_smul]
  · intro i
    have hv := congrArg (addVal R) (hd i.rev)
    rw [hπ.addVal_pow, addVal_mul, s.val] at hv
    have he : (m : ℕ∞) = ↑(a i.rev) + ↑(m - a i.rev) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (s.le_exponent hπ h _)]
    exact WithTop.add_left_cancel (ENat.natCast_ne_top (a i.rev)) (hv.symm.trans he)

end Diagonal

variable [IsTorsionFree R B] (g : Generator A) (s : Diagonal A.toSubmodule a)
  (hπ : Irreducible π) (h : IsConductorExponent A π m)

include g s hπ h in
theorem length_defect :
    Module.length R (defect A π m) + ↑(2 * ∑ i, a i) = ↑(n * m) := by
  obtain ⟨u⟩ := s.reflected hπ h
  have he := length_power h
  rw [u.length, (g.conductorDiagonal hπ h s).length] at he
  have hs : (∑ i : Fin n, (m - a i.rev)) + ∑ i, a i = n * m := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := n)) a, ← Finset.sum_add_distrib]
    simp only [Fin.revPerm_apply, Nat.sub_add_cancel (s.le_exponent hπ h _)]
    simp
  rw [two_mul, Nat.cast_add, ← add_assoc, ← he, ← Nat.cast_add, hs]

include g s hπ h in
theorem pair_le [Module.Finite R B] (ha : Monotone a) (i : Fin n) :
    a i + a i.rev ≤ m := by
  obtain ⟨u⟩ := s.reflected hπ h
  have hm : Monotone (fun j : Fin n ↦ m - a j.rev) :=
    fun _ _ hij ↦ Nat.sub_le_sub_left (ha (Fin.rev_anti hij)) _
  have hc := u.compare (g.conductorDiagonal hπ h s) hm ha (power_le_conductor h) i
  have := s.le_exponent hπ h i.rev
  omega

end Ramification.DVR
