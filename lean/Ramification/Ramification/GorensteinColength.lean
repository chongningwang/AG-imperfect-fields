/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LiftPairing
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The self-contained Gorenstein colength criterion (Lemma 2.9) -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open PowerSeries

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

variable {A} {q : ℕ} (p : Parameter A q) [FiniteDimensional k (ResidueField B)]

namespace Parameter

theorem gorenstein_of_form {f : Dual k B} (hf : ParameterForm A (p.t ^ q) f) :
    letI := p.algebra
    DVR.IsGorenstein p.lattice := by
  let _ := p.algebra
  have := p.tower
  have := p.finite
  have := p.free_rank.2.1
  let L := p.lattice
  let _ : Module k L := inferInstanceAs (Module k A)
  have : IsScalarTower k k⟦X⟧ L :=
    ⟨fun r s x ↦ Subtype.ext (smul_assoc r s (x.val : B))⟩
  have : Module.Finite k⟦X⟧ L := inferInstanceAs (Module.Finite k⟦X⟧ p.lattice.toSubmodule)
  let b := Module.finBasis k⟦X⟧ L
  let g : Dual k L := f.comp A.toSubmodule.subtype
  have hX (z : L) : g ((X : k⟦X⟧) • z) = 0 := by
    change f (p.eval X * z.val) = 0
    rw [p.he]
    exact hf.1 _ z.property
  obtain ⟨ρ, hρ⟩ := lift_form b g hX
  have hb : Function.Bijective (productDual ρ) := by
    apply product_bijective b ρ
    intro x hx
    obtain ⟨a, ha, he⟩ := hf.2 x.val x.property fun y hy ↦
      (hρ (x * (⟨y, hy⟩ : L))).symm.trans (hx _)
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    change x.val = p.eval X * a
    rw [p.he, he]
  refine ⟨ρ, fun l ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hb.surjective l
  exact ⟨x, fun _ ↦ rfl, fun y hy ↦ hb.injective (LinearMap.ext fun z ↦ (hy z).symm)⟩

theorem gorenstein_of_colength
    (he : finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule)) :
    letI := p.algebra
    DVR.IsGorenstein p.lattice := by
  obtain ⟨f, hf⟩ := exists_parameter_form A he (p.t ^ q) (pow_ne_zero _ p.ht.ne_zero)
    (fun h ↦ p.ht.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self _ p.hq.ne') h))
  exact p.gorenstein_of_form hf

theorem conductor_colength
    (hg : letI := p.algebra; DVR.IsGorenstein p.lattice) :
    letI := p.algebra
    haveI := p.tower
    finrank k (p.lattice ⧸ DVR.conductor p.lattice) = finrank k (B ⧸ A.toSubmodule) := by
  let _ := p.algebra
  have := p.tower
  have := p.finite
  have := p.free_rank.1
  obtain ⟨g⟩ := DVR.gorenstein_iff_generator.mp hg
  obtain ⟨a, _, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted p.lattice.toSubmodule
    (p.free_rank.2.2.2.trans p.free_rank.2.2.1.symm)
  have hd := g.conductorDiagonal irreducible_X p.conductorExponent s
  change _ = finrank k (B ⧸ p.lattice.toSubmodule)
  rw [dimension k, dimension k, hd.length, s.length]

theorem colength_of_gorenstein (hg : letI := p.algebra; DVR.IsGorenstein p.lattice) :
    finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule) := by
  let _ := p.algebra
  have := p.tower
  let I := (maximalIdeal B ^ conductorOrder A).restrictScalars k
  have hi : I ≤ A.toSubmodule := fun _ ↦ conductor_mem A
  have : FiniteDimensional k (B ⧸ I) := finite_thickening (k := k) (B := B) _
  let f := I.mkQ.comp A.toSubmodule.subtype
  have hr : LinearMap.range f = A.toSubmodule.map I.mkQ := by
    rw [show f = _ from rfl, LinearMap.range_comp, Submodule.range_subtype]
  have hk : LinearMap.ker f = (DVR.conductor p.lattice).restrictScalars k := by
    ext x
    change I.mkQ x.val = 0 ↔ ∀ b : B, x.val * b ∈ A
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact conductor_iff A x.val
  have h := (A.toSubmodule.map I.mkQ).finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotient I A.toSubmodule hi).finrank_eq,
    ← hr, ← f.quotKerEquivRange.finrank_eq, hk] at h
  rw [← conductor_dimension A, ← h, two_mul]
  exact congrArg (_ + ·) (p.conductor_colength hg)

theorem gorenstein_iff_colength :
    (letI := p.algebra; DVR.IsGorenstein p.lattice) ↔
      finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule) :=
  ⟨p.colength_of_gorenstein, p.gorenstein_of_colength⟩

end Parameter

end Ramification.Normalization
