/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import TauCeti.RingTheory.Length
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # The local algebra of a geometric fiber over a finite residue extension -/

@[expose] public section
noncomputable section

open Module
open scoped TensorProduct

universe u

namespace Curves.ConstantExtension

variable (E F L : Type u) [Field E] [Field F] [Field L]
  [Algebra E F] [Algebra E L]

theorem fiber_local [IsPurelyInseparable E F] (σ : F →ₐ[E] L) :
    IsLocalRing (L ⊗[E] F) := by
  let j := Algebra.TensorProduct.lift (AlgHom.id L L) σ (fun _ _ ↦ Commute.all _ _)
  have : IsLocalHom j.toRingHom := by
    constructor
    intro x hx
    obtain ⟨n, hn, a, ha⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct x
    have he : a = j x ^ n := by rw [← map_pow, ← ha, j.commutes]; rfl
    have hu : IsUnit a := he.symm ▸ hx.pow n
    exact isUnit_of_dvd_unit (dvd_pow_self _ hn.ne') (ha ▸ hu.map (algebraMap L _))
  exact j.domain_isLocalRing

theorem fiber_span :
    Submodule.span L (Set.range (Algebra.TensorProduct.includeRight : F →ₐ[E] L ⊗[E] F)) = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | tmul x y =>
    have h : (1 : L) ⊗ₜ[E] y ∈ Submodule.span L
        (Set.range (Algebra.TensorProduct.includeRight : F →ₐ[E] L ⊗[E] F)) :=
      Submodule.subset_span ⟨y, rfl⟩
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      Submodule.smul_mem _ x h

variable (k : Type u) [Field k] [Algebra k F] [Algebra k L]

theorem exists_fiber_algebra [FiniteDimensional k F] [IsAlgClosed L] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra L T) (_ : IsLocalRing T)
      (_ : FiniteDimensional L T) (i : F →+* T),
      i.comp (algebraMap k F) = (algebraMap L T).comp (algebraMap k L) ∧
      Submodule.span L (Set.range i) = ⊤ ∧ finrank L T = Field.finInsepDegree k F ∧
      ∃ j : T →ₐ[L] L, IsLocalHom j.toRingHom := by
  let E := separableClosure k F
  let σ : F →ₐ[k] L := IsAlgClosed.lift
  let τ : E →ₐ[k] L := σ.comp E.val
  let _ := τ.toRingHom.toAlgebra
  let φ : F →ₐ[E] L := { σ.toRingHom with commutes' := fun _ ↦ rfl }
  let i : F →ₐ[E] L ⊗[E] F := Algebra.TensorProduct.includeRight
  refine ⟨_, inferInstance, inferInstance, fiber_local E F L φ, inferInstance,
    i.toRingHom, RingHom.ext fun x ↦ ?_, fiber_span E F L, ?_, ?_⟩
  · change i (algebraMap k F x) = algebraMap L (L ⊗[E] F) (algebraMap k L x)
    rw [IsScalarTower.algebraMap_apply k E F, i.commutes,
      IsScalarTower.algebraMap_apply E L (L ⊗[E] F)]
    exact congrArg (algebraMap L _) (τ.commutes x)
  · rw [finrank_baseChange]
    rfl
  · let j := Algebra.TensorProduct.lift (AlgHom.id L L) φ (fun _ _ ↦ Commute.all _ _)
    have := fiber_local E F L φ
    exact ⟨j, IsLocalHom.of_surjective _ (fun x ↦ ⟨algebraMap L _ x, j.commutes x⟩)⟩

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra L R] [Algebra L T]

theorem surjective_of_fiber_span (i : F →+* T) (g : R →ₐ[L] T)
    (hs : Submodule.span L (Set.range i) = ⊤)
    (h : ∀ a, ∃ b, g b = i a) : Function.Surjective g := by
  change Function.Surjective g.toLinearMap
  apply LinearMap.range_eq_top.mp
  rw [← hs]
  exact le_antisymm (by rw [hs]; exact le_top)
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr h))

theorem fiber_length_le [IsLocalRing R] [IsAlgClosed L]
    [FiniteDimensional L (IsLocalRing.ResidueField R)]
    (g : R →ₐ[L] T) (hg : Function.Surjective g) (I : Ideal R) (hI : I ≤ RingHom.ker g) :
    (finrank L T : ℕ∞) ≤ length R (R ⧸ I) := by
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower L R T := .of_algebraMap_eq fun x ↦ (g.commutes x).symm
  let f := I.liftQ (Algebra.linearMap R T) hI
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨r, rfl⟩ := hg t
    exact ⟨I.mkQ r, rfl⟩
  have he : finrank L (IsLocalRing.ResidueField R) = 1 :=
    (LinearEquiv.ofBijective (Algebra.linearMap L (IsLocalRing.ResidueField R))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).finrank_eq.symm.trans (finrank_self L)
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField L R T, he, mul_one]
  exact (ENat.natCast_toNat_le_self _).trans (length_le_of_surjective f hf)

end Curves.ConstantExtension
