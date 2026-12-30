/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilFree
public import Surfaces.Eff.PencilPullback

/-! # Splitting the exceptional pencil with the given unit summand -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace Pencil

variable {K : Type u} [Field K]

theorem quotient_split {E : Scheme.{u}} (f : E ⟶ projectiveLine K) [IsFinite f]
    (dim : topologicalKrullDim E = 1)
    (h : Subsingleton (Cohomology (quotient f) 0))
    (h' : Subsingleton (Cohomology (quotient f) 1)) :
    Nonempty (ShortComplex.cokernelSequence (unitMap f)).Splitting ∧
      ∃ (I : Type u) (_ : Fintype I),
        Nonempty ((twistOne K).obj ⊗ quotient f ≅ ∐ (fun _ : I ↦ unit (projectiveLine K))) := by
  have : ((pushforward f).obj (unit E)).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f (unit E)
  have : (quotient f).IsFinitePresentation := isFinitePresentation_cokernel (unitMap f)
  obtain ⟨I, fin, ⟨e⟩, _⟩ := trivial_of_acyclic _ h h'
  exact ⟨split_of_trivial f dim e, I, fin, ⟨e⟩⟩

end Pencil

theorem RationalModel.exceptional_pencil_split {k : Type u} [Field k] [Infinite k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let E := B.subscheme
    let i := B.subschemeι ≫ V.ι
    let L := (InvertibleSheaf.pullback i).obj
      J.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    let _ := point_maximal y cl U hy
    let _ := Ideal.Quotient.field (J.ideal U)
    let K := Γ(Y, U.val) ⧸ J.ideal U
    ∃ (_ : E.Over (Spec (.of K))) (p : E ⟶ projectiveLine K),
      p.IsOver (Spec (.of K)) ∧ IsFinite p ∧ IsDominant p ∧
      Nonempty (L.obj ≅ (Scheme.Modules.pullback p).obj (Pencil.twistOne K).obj) ∧
      Nonempty (ShortComplex.cokernelSequence (Pencil.unitMap p)).Splitting ∧
      ∃ (I : Type u) (_ : Fintype I),
        Nonempty ((Pencil.twistOne K).obj ⊗ Pencil.quotient p ≅
          ∐ (fun _ : I ↦ unit (projectiveLine K))) := by
  intro J f V B E i L mx fieldI K
  obtain ⟨es, p, over, fin, dom, iso, h₀, h₁⟩ := h.exceptional_pencil_pullback y cl U hy
  obtain ⟨_, _, dim, _⟩ := h.exceptional_duality y cl U hy
  exact ⟨es, p, over, fin, dom, iso, Pencil.quotient_split p dim h₀ h₁⟩

end Surfaces.Eff
