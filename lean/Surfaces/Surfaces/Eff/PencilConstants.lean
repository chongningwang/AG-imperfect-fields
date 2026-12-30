/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProductVanishing
public import Surfaces.Eff.DualizingAt

/-! # Change of the field of a dualizing trace using exact constants -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k K : Type u} [Field k] [Field K]

/-- Composition with any nonzero functional works even for an inseparable extension. -/
theorem dual_restriction [Algebra k K] [Module.Finite k K]
    (l : K →ₗ[k] k) (hl : l ≠ 0) (V : Type u) [AddCommGroup V]
    [Module K V] [Module k V] [IsScalarTower k K V] [Module.Finite k V] :
    Function.Bijective (fun p : V →ₗ[K] K ↦ l.comp (p.restrictScalars k)) := by
  have := Module.Finite.of_restrictScalars_finite k K V
  have := Module.Finite.trans (R := k) K (Module.Dual K V)
  let T : Module.Dual K V →ₗ[k] Module.Dual k V :=
    { toFun := fun p ↦ l.comp (p.restrictScalars k)
      map_add' := fun p q ↦ by ext x; exact l.map_add _ _
      map_smul' := fun a p ↦ by ext x; exact l.map_smul a (p x) }
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    ext x
    change p x = 0
    by_contra ne
    apply hl
    ext a
    have h : l (p ((a / p x) • x)) = 0 := DFunLike.congr_fun hp _
    rw [LinearMap.map_smul, smul_eq_mul, div_mul_cancel₀ _ ne] at h
    exact h
  have dim : Module.finrank k (Module.Dual K V) = Module.finrank k (Module.Dual k V) := by
    rw [← Module.finrank_mul_finrank k K (Module.Dual K V), Subspace.dual_finrank_eq,
      Module.finrank_mul_finrank, Subspace.dual_finrank_eq]
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of k))]

private theorem change_trace [Algebra k K] [Module.Finite k K]
    (compat : ∀ a, baseRingToGlobalSections K X (algebraMap k K a) =
      baseRingToGlobalSections k X a) (amp : HasAmpleLine X)
    {W : X.Modules} [W.IsFinitePresentation] {n : ℕ}
    (h : DualizingAt k X n W) : DualizingAt K X n W := by
  have tower (M : X.Modules) : IsScalarTower k K (Cohomology M n) :=
    IsScalarTower.of_algebraMap_smul fun a x ↦ by
      rw [base_smul_cohomology, base_smul_cohomology, compat]
  have : Nontrivial (Module.Dual k K) :=
    Module.finrank_pos_iff.mp (by rw [Subspace.dual_finrank_eq]; exact Module.finrank_pos)
  obtain ⟨l, hl⟩ := exists_ne (0 : Module.Dual k K)
  obtain ⟨t, ht⟩ := h
  have := tower W
  have := amp.finite (k := k) W n
  obtain ⟨r, hr⟩ := (dual_restriction l hl (Cohomology W n)).2 t
  refine ⟨r, fun M fp ↦ ?_⟩
  have := tower M
  have := amp.finite (k := k) M n
  apply (Function.Bijective.of_comp_iff' (dual_restriction l hl (Cohomology M n)) _).mp
  rw [← hr] at ht
  convert ht M fp using 1
  funext b
  ext x
  simp only [Function.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    coe_cohomologyMapBaseLinear]

/-- Recover the scalar tower from the ring of global functions. No compatibility
between independently chosen scheme structure maps needs to be assumed. -/
theorem DualizingAt.of_exact_constants {W : X.Modules} [W.IsFinitePresentation] {n : ℕ}
    (h : DualizingAt k X n W) (amp : HasAmpleLine X)
    (con : Function.Bijective (baseRingToGlobalSections K X)) : DualizingAt K X n W := by
  let e := RingEquiv.ofBijective (baseRingToGlobalSections K X) con
  let ι := e.symm.toRingHom.comp (baseRingToGlobalSections k X)
  let _ : Algebra k K := ι.toAlgebra
  have compat (a : k) : baseRingToGlobalSections K X (algebraMap k K a) =
      baseRingToGlobalSections k X a := e.apply_symm_apply _
  let g : K →ₗ[k] Γ(unit X, ⊤) :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun a b ↦ by
        refine Eq.trans ?_ (base_smul_globalSections k X (unit X) a (e b)).symm
        rw [Algebra.smul_def, map_mul]
        exact congrArg (· * e b) (compat a) }
  have := amp.finite (k := k) (unit X) 0
  have : Module.Finite k Γ(unit X, ⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k X (unit X))
  have : Module.Finite k K := Module.Finite.of_injective g e.injective
  exact change_trace compat amp h

end Surfaces.Eff
