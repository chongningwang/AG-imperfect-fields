/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.Different
public import Mathlib.LinearAlgebra.Quotient.Pi

/-! # Decomposition of the trace cokernel over a finite product -/

@[expose] public section
noncomputable section

open Algebra Module IsLocalRing

namespace Curves.Different

variable (A : Type*) [CommRing A] {ι : Type*} (B : ι → Type*)
  [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]

/-- The cokernel of the adjoint of the algebra trace pairing. -/
abbrev traceCokernel (S : Type*) [CommRing S] [Algebra A S] :=
  Dual A S ⧸ LinearMap.range (traceForm A S)

variable {A} in
/-- Transport the trace cokernel along an isomorphism of algebras over the base. -/
def traceCokernelCongr {S T : Type*} [CommRing S] [CommRing T] [Algebra A S] [Algebra A T]
    (e : S ≃ₐ[A] T) : traceCokernel A S ≃ₗ[A] traceCokernel A T := by
  have h (s : S) :
      e.symm.toLinearEquiv.dualMap (traceForm A S s) = traceForm A T (e s) := by
    ext t
    change trace A S (s * e.symm t) = trace A T (e s * t)
    rw [← trace_eq_of_algEquiv e, map_mul, AlgEquiv.apply_symm_apply]
  refine Submodule.Quotient.equiv _ _ e.symm.toLinearEquiv.dualMap ?_
  ext g
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨e s, (h s).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := e.surjective t
    exact ⟨_, ⟨s, rfl⟩, h s⟩

private theorem length_pi_target [Fintype ι] {M : Type*} [AddCommGroup M] [Module A M]
    (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
    (e : M ≃ₗ[A] ∀ i, N i) : Module.length A M = ∑ i, Module.length A (N i) :=
  e.length_eq.trans (Module.length_pi_of_fintype A N)

section Free

variable [∀ i, Free A (B i)] [∀ i, Module.Finite A (B i)] [DecidableEq ι]

variable [Finite ι] in
/-- The trace of an element supported on one factor equals its trace on that factor. -/
theorem trace_single (i : ι) (x : B i) :
    trace A (∀ j, B j) (Pi.single i x) = trace A (B i) x := by
  let f : (∀ j, B j) →ₗ[A] B i := LinearMap.proj i
  let g := (LinearMap.single A B i).comp (lmul A (B i) x)
  have h₁ : g.comp f = lmul A (∀ j, B j) (Pi.single i x) := by
    apply LinearMap.ext
    intro y
    exact Pi.single_mul_left (i := i) (f := y) x
  have h₂ : f.comp g = lmul A (B i) x := by
    apply LinearMap.ext
    intro y
    exact Pi.single_eq_same i (x * y)
  rw [trace_apply, trace_apply, ← h₁, ← h₂]
  exact LinearMap.trace_comp_comm' f g

variable [Fintype ι]

private theorem traceForm_single (x : ∀ j, B j) (i : ι) :
    (LinearMap.lsum A B A).symm (traceForm A (∀ j, B j) x) i = traceForm A (B i) (x i) := by
  ext y
  change trace A (∀ j, B j) (x * Pi.single i y) = trace A (B i) (x i * y)
  rw [← Pi.single_mul_right, trace_single]

theorem map_trace_range :
    (LinearMap.range (traceForm A (∀ j, B j))).map
      (LinearMap.lsum A B A (M := A)).symm.toLinearMap =
      Submodule.pi Set.univ (fun i ↦ LinearMap.range (traceForm A (B i))) := by
  ext g
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩ i _
    exact ⟨x i, (traceForm_single A B x i).symm⟩
  · intro hg
    choose x hx using fun i ↦ (show ∃ x, traceForm A (B i) x = g i from hg i trivial)
    exact ⟨_, ⟨x, rfl⟩, funext fun i ↦ (traceForm_single A B x i).trans (hx i)⟩

/-- The trace cokernel of a product splits into the trace cokernels of its factors. -/
def traceCokernelPi : traceCokernel A (∀ i, B i) ≃ₗ[A] ∀ i, traceCokernel A (B i) :=
  (Submodule.Quotient.equiv _ _ (LinearMap.lsum A B A).symm (map_trace_range A B)).trans
    (Submodule.quotientPi _)

omit [DecidableEq ι] in
theorem traceCokernel_length_sum :
    Module.length A (traceCokernel A (∀ i, B i)) =
      ∑ i, Module.length A (traceCokernel A (B i)) := by
  classical
  exact length_pi_target A (fun i ↦ traceCokernel A (B i)) (traceCokernelPi A B)

end Free

variable [IsDomain A] [IsDiscreteValuationRing A] [∀ i, IsDomain (B i)]
  [∀ i, IsDiscreteValuationRing (B i)] [∀ i, IsTorsionFree A (B i)] [∀ i, Module.Finite A (B i)]
  (K : Type*) (L : ι → Type*) [Field K] [∀ i, Field (L i)]
  [Algebra A K] [∀ i, Algebra (B i) (L i)] [∀ i, Algebra A (L i)] [∀ i, Algebra K (L i)]
  [∀ i, IsScalarTower A (B i) (L i)] [∀ i, IsScalarTower A K (L i)]
  [IsFractionRing A K] [∀ i, IsFractionRing (B i) (L i)] [∀ i, Algebra.IsSeparable K (L i)]

/-- For a product of finite separable DVR extensions the summands are the local inverse
differents modulo their integral lattices. -/
def traceCokernelPiEquiv [Finite ι] : traceCokernel A (∀ i, B i) ≃ₗ[A]
    ∀ i, quotient A (B i) K (L i) := by
  classical
  let _ := Fintype.ofFinite ι
  have (i : ι) : Free A (B i) := Module.free_of_finite_type_torsion_free'
  have (i : ι) : FiniteDimensional K (L i) :=
    finite_extension A (B i) K (L i)
  exact (traceCokernelPi A B).trans
    (LinearEquiv.piCongrRight fun i ↦ traceCokernelEquiv A (B i) K (L i))

variable [Fintype ι] [∀ i, IsLocalHom (algebraMap A (B i))]

include K L in
/-- The local length at the base point counts the branches with their residue degrees. -/
theorem traceCokernelPi_length :
    Module.length A (traceCokernel A (∀ i, B i)) =
      ∑ i, (Module.finrank (ResidueField A) (ResidueField (B i)) : ℕ∞) * exponent A (B i) := by
  have (i : ι) : Free A (B i) := Module.free_of_finite_type_torsion_free'
  rw [traceCokernel_length_sum A B]
  exact Finset.sum_congr rfl fun i _ ↦ traceCokernel_length A (B i) K (L i)

include K L in
/-- Weighting at the base by the ground-field degree gives the ground-field weight on
each branch. -/
theorem weighted_traceCokernelPi_length (k : Type*) [Field k] [Algebra k (ResidueField A)]
    [Module.Finite k (ResidueField A)] [∀ i, Algebra k (ResidueField (B i))]
    [∀ i, IsScalarTower k (ResidueField A) (ResidueField (B i))] :
    Module.finrank k (ResidueField A) * (Module.length A (traceCokernel A (∀ i, B i))).toNat =
      ∑ i, Module.finrank k (ResidueField (B i)) * exponent A (B i) := by
  rw [traceCokernelPi_length A B K L]
  simp only [← Nat.cast_mul, ← Nat.cast_sum, ENat.toNat_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← mul_assoc, Module.finrank_mul_finrank]

end Curves.Different
