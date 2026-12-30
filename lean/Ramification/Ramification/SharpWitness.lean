/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.PropositionFourSeven

/-! # The completed cusp ring and the examples over a rational function field -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module
open Curves Curves.ConstantExtension Curves.Modification IsLocalRing PowerSeries

universe u

namespace Ramification.Sharp

open Ramification.Curve
attribute [local instance] line_regular lineModel_regular Curves.ConstantExtension.over

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e)

include he in
theorem monomial_image {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra k B] [IsAdicComplete (maximalIdeal B) B] [FiniteDimensional k (ResidueField B)]
    {A : Subalgebra k B} [FiniteDimensional k (B ⧸ A.toSubmodule)]
    {u : B} (hu : Irreducible u) (hr : finrank k (ResidueField B) = 1)
    (hp : u ^ p ∈ A) (hs : u ^ (p ^ e + 1) ∈ A)
    (hd : 2 * finrank k (B ⧸ A.toSubmodule) = p ^ e * (p - 1)) :
    ∃ v : k⟦X⟧ →ₐ[k] B, v X = u ^ p ∧
      A = Algebra.adjoin k (insert (u ^ (p ^ e + 1)) (Set.range v)) := by
  have hpos := (Fact.out : p.Prime).pos
  obtain ⟨v, hv⟩ := Normalization.exists_parameter k (show u ^ p ∈ maximalIdeal B from
    Ideal.pow_mem_of_mem _ hu.not_isUnit _ hpos)
  obtain ⟨d, hd'⟩ := dvd_pow_self p he.ne'
  have hq := pow_pos hpos e
  have hn : d ≠ 0 := by intro h; rw [hd', h, mul_zero] at hq; omega
  let f := v.comp (expand d hn)
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k k⟦X⟧ B := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  have ht : algebraMap k⟦X⟧ B X = u ^ p ^ e := by
    change v (expand d hn X) = _
    rw [expand_X, map_pow, hv, ← pow_mul, hd']
  exact ⟨v, hv, (Cusp.recognize hu hr he ht hp hs hd).trans
    (Cusp.algebra_eq k hu ht hr (dvd_pow_self p he.ne') hq v hv fun a ↦ ⟨expand d hn a, rfl⟩)⟩

variable {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]

def SingleCusp (k : Type u) [Field k] {V W : Scheme.{u}} [V.Over (Spec (.of k))]
    [W.Over (Spec (.of k))] (ν : V ⟶ W) [ν.IsOver (Spec (.of k))] (p q : ℕ) : Prop :=
  ∃ w : closedPoints V, (∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 ↔ x = w) ∧
    finrank k (V.residueField w.val) = 1 ∧
    ∃ u : completedStalk w.val, Irreducible u ∧ ∃ v : k⟦X⟧ →ₐ[k] completedStalk w.val,
      v X = u ^ p ∧ completedBase ν k w.val =
        Algebra.adjoin k (insert (u ^ (q + 1)) (Set.range v))

include he in
theorem single_cusp_of_support (hi : Function.Injective ν)
    (hd : 2 * deltaSum k ν hi = p ^ e * (p - 1)) (w : closedPoints V)
    (hr : finrank k (V.residueField w.val) = 1)
    (hw : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 → x = w)
    (ht : completedDelta ν k w.val ≠ 0 → ∃ t : V.presheaf.stalk w.val, Irreducible t ∧
      t ^ p ∈ (stalkAlg k ν w.val).range ∧ t ^ (p ^ e + 1) ∈ (stalkAlg k ν w.val).range) :
    SingleCusp k ν p (p ^ e) := by
  have hn := positive_drop ν hi hd
  have heq := delta_at ν hi w hw hn
  have hh : completedDelta ν k w.val ≠ 0 := heq.symm ▸ hn
  have := closedPoint_dvr k w
  have := (completed_spec ν k w.val (fun _ h ↦ hi h)).1
  have hr' := completed_residue k w hr
  have := Module.finite_of_finrank_pos (hr'.symm ▸ one_pos : 0 < finrank k
    (ResidueField (completedStalk w.val)))
  obtain ⟨t, hu, hp, hs⟩ := ht hh
  exact ⟨w, fun x ↦ ⟨hw x, fun h ↦ h.symm ▸ hh⟩, hr, _, completed_uniformizer hu,
    monomial_image he (completed_uniformizer hu) hr' (completed_power k ν _ hp)
      (completed_power k ν _ hs) ((congrArg (2 * ·) heq).trans hd)⟩

variable {a : k} (ha : ∀ b : k, b ^ p ≠ a) (s : Source k p e)

include ha he in
theorem Source.cusp_witness (h : First a p e s.E) :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    ∃ d : SeparableFactor k s.cover,
      let _ := d.overK
      let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
      ∃ (ν : d.Z ⟶ ConstantExtension.base k k s.curve) (_ : ν.IsOver (Spec (.of k))),
        IsFinite ν ∧ IsModification ν ∧ Function.Injective ν ∧ SingleCusp k ν p (p ^ e) := by
  intro _
  have := s.first_geometric he h
  obtain ⟨d, _, ν, hn, hf, hm, fac, hi, _, _, _, _⟩ := (s.first_stable he ha h).1
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  obtain ⟨z, hz, hg, x, y, hx, hy⟩ := s.parameter he h d
  obtain ⟨i, hi'⟩ := coordinate_equiv hz hg
  have ht := s.first_twist_genus he h d
  dsimp only at ht
  have har := s.first_arithmetic_genus he ha h
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k s.curve
  have := ConstantExtension.curve k k s.curve
  have hd := deltaSum_genus k d.π ν hi
  rw [ht, zero_add] at hd
  have hδ : 2 * deltaSum k ν hi = p ^ e * (p - 1) := by rw [← hd, har]
  have H := cusp_point ν hi he (d.π.functionFieldAlgHom k) hz hg hx hy
    (PowerSpan.regular_power_mem k p e d.π ν (projection k k s.curve) _ fac) i hi'
  exact ⟨d, ν, hn, hf, hm, hi, single_cusp_of_support he ν hi hδ _ (rationalZero_degree i)
    (fun w hw ↦ (H w hw).1) (fun hw ↦ (H _ hw).2)⟩

theorem variable_not_power (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] :
    ∀ b : RatFunc k, b ^ p ≠ RatFunc.X :=
  Curves.Infinity.not_power (n := 1) (by simp) (Fact.out : p.Prime).not_dvd_one

include he in
/-- The manuscript takes the constant field here to be the algebraic closure of the prime field. -/
theorem rational_examples (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ s r : Source (RatFunc k) p e, SharpPair RatFunc.X s r :=
  propositionFourSeven he (variable_not_power k p)

end Ramification.Sharp
