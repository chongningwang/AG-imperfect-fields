/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.SmoothResidue
public import Curves.CompletedDelta

/-! # Smoothness on and off the support of a modification -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

theorem smooth_of_closedPoints
    (h : ∀ x : closedPoints X, x.val ∈ (X ↘ Spec (.of k)).smoothLocus) :
    Smooth (X ↘ Spec (.of k)) := by
  have := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  refine top_unique fun x _ ↦ ?_
  by_contra hn
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
    (show ((↑(X ↘ Spec (.of k)).smoothLocus : Set X)ᶜ).Nonempty from ⟨x, hn⟩)
    (X ↘ Spec (.of k)).smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  exact hy (h ⟨y, hc⟩)

namespace Modification

variable {V W : Scheme.{u}} [V.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  [V.IsCurveOver k] [W.IsCurveOver k] (ν : V ⟶ W) [ν.IsOver (Spec (.of k))]
  [IsFinite ν] [IsModification ν] (hi : Function.Injective ν)

include hi in
theorem stalk_surjective_of_delta_zero (x : V) (hx : completedDelta ν k x = 0) :
    Function.Surjective (ν.stalkMap x) := by
  let _ := (ν.stalkMap x).hom.toAlgebra
  have := stalkTower ν k x
  have := finite_localQuotient ν k x (fun _ h ↦ hi h)
  rw [(completed_spec ν k x (fun _ h ↦ hi h)).2, localDelta, Module.finrank_zero_iff] at hx
  intro b
  have hb : b ∈ (1 : Submodule (W.presheaf.stalk (ν x)) (V.presheaf.stalk x)) :=
    (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
  rw [Submodule.one_eq_range] at hb
  exact hb

include hi in
theorem stalk_iso_of_delta_zero (x : V) (hx : completedDelta ν k x = 0) :
    IsIso (ν.stalkMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨ν.stalkMap_injective_of_isDominant x, stalk_surjective_of_delta_zero k ν hi x hx⟩

include hi in
theorem smoothAt_of_delta_zero (x : V) (hx : completedDelta ν k x = 0) :
    x ∈ (V ↘ Spec (.of k)).smoothLocus ↔ ν x ∈ (W ↘ Spec (.of k)).smoothLocus := by
  have := stalk_iso_of_delta_zero k ν hi x hx
  have ht := stalkTower ν k x
  have he : algebraMap k (V.presheaf.stalk x) =
      (ν.stalkMap x).hom.comp (algebraMap k (W.presheaf.stalk (ν x))) := by
    let _ := (ν.stalkMap x).hom.toAlgebra
    exact IsScalarTower.algebraMap_eq k (W.presheaf.stalk (ν x)) (V.presheaf.stalk x)
  rw [smoothAt_iff, smoothAt_iff, ← RingHom.formallySmooth_algebraMap,
    ← RingHom.formallySmooth_algebraMap, he]
  exact RingHom.FormallySmooth.respectsIso.cancel_right_isIso
    (CommRingCat.ofHom (algebraMap k (W.presheaf.stalk (ν x)))) _

include hi in
theorem smooth_of_separable_support [IsRegular V]
    (hs : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
      Algebra.IsSeparable k (V.residueField x.val))
    (ho : ∀ x : closedPoints V, completedDelta ν k x.val = 0 →
      ν x.val ∈ (W ↘ Spec (.of k)).smoothLocus) :
    Smooth (V ↘ Spec (.of k)) := by
  apply smooth_of_closedPoints
  intro x
  by_cases hx : completedDelta ν k x.val = 0
  · exact (smoothAt_of_delta_zero k ν hi x.val hx).mpr (ho x hx)
  · exact smoothAt_of_separable k V x.val (hs x hx)

end Modification

end Curves
