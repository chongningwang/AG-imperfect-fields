/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ArtinSchreier
public import Curves.SeparableFactor

/-! # Artin–Schreier generators of separable factors -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

open IntermediateField

theorem artin_generator {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : ℕ} [Fact p.Prime] (hd : finrank F E = p) {r : F} {z : E}
    (hz : z ^ p - z = algebraMap F E r) (hn : ∀ b : F, b ^ p - b ≠ r) :
    adjoin F {z} = ⊤ := by
  have := isSimpleOrder_of_finrank_prime F E (by rw [hd]; exact Fact.out)
  rcases eq_bot_or_eq_top (adjoin F {z}) with h | h
  · have hm := mem_adjoin_simple_self F z
    rw [h, mem_bot] at hm
    obtain ⟨b, rfl⟩ := hm
    exact (hn b ((algebraMap F E).injective (by rw [map_sub, map_pow, hz]))).elim
  · exact h

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
  {f : X ⟶ Y} [IsDominant f] (d : SeparableFactor k f)
  {p : ℕ} [Fact p.Prime] [CharP Y.functionField p]

theorem SeparableFactor.artin_root {r : Y.functionField} {z : X.functionField}
    (hz : z ^ p - z = f.functionFieldMap.hom r) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.curve
    let _ := d.πDominant
    let _ := d.hDominant
    ∃ w : d.Z.functionField, d.π.functionFieldMap.hom w = z ∧
      w ^ p - w = d.h.functionFieldMap.hom r := by
  intro _ _ _ _
  have hs : IsSeparable Y.functionField z :=
    (Curves.ArtinSchreier.separable p r).of_dvd (minpoly.dvd _ _ (by
      rw [map_sub, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
      exact hz))
  let a : separableClosure Y.functionField X.functionField :=
    ⟨z, mem_separableClosure_iff.mpr hs⟩
  refine ⟨d.equiv.symm a, (d.upper _).trans (congrArg _ (d.equiv.apply_symm_apply a)), ?_⟩
  apply d.equiv.injective
  rw [map_sub, map_pow, d.equiv.apply_symm_apply, d.lower]
  exact Subtype.ext hz

theorem SeparableFactor.artin_presentation [IsRegular Y] [IsFinite f]
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
      Field.finSepDegree Y.functionField X.functionField = p)
    {r : Y.functionField} {z : X.functionField}
    (hz : z ^ p - z = f.functionFieldMap.hom r)
    (hn : ∀ b : Y.functionField, b ^ p - b ≠ r) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.curve
    let _ := d.hDominant
    let _ := d.h.functionFieldMap.hom.toAlgebra
    ∃ w : d.Z.functionField, w ^ p - w = d.h.functionFieldMap.hom r ∧
      adjoin Y.functionField {w} = ⊤ ∧ IsGalois Y.functionField d.Z.functionField := by
  intro _ _ _ _
  obtain ⟨w, _, hw⟩ := d.artin_root hz
  have hg := artin_generator (d.degree.trans hd) (z := w) (r := r) hw hn
  exact ⟨w, hw, hg, TauCeti.ArtinSchreier.isGalois hw hg⟩

end Curves.Cover
