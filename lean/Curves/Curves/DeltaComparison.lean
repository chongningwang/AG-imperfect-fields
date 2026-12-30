/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.NormalizationComparison
public import Curves.CompletedIso
public import Curves.GeometricGenus

/-! # Delta invariants are unchanged under isomorphisms of source models -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Modification

variable (k : Type u) [Field k] {V W Z : Scheme.{u}} [V.Over (Spec (.of k))]
  [W.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  (i : V ⟶ Z) [i.IsOver (Spec (.of k))] [IsIso i]
  (g : Z ⟶ W) [g.IsOver (Spec (.of k))]

theorem completedDelta_iso (x : V) :
    completedDelta g k (i x) = completedDelta (i ≫ g) k x := by
  have h := completedBase_map k i g x
  exact (Submodule.Quotient.equiv (completedBase g k (i x)).toSubmodule
    (completedBase (i ≫ g) k x).toSubmodule (completedIso k i x).toLinearEquiv
    (congrArg Subalgebra.toSubmodule h)).finrank_eq

variable [IsIntegral V] [IsIntegral Z] [W.IsCurveOver k] [IsFinite g] [IsModification g]

theorem delta_completed (hi : Function.Injective g) (x : Z) :
    delta g k (g x) = completedDelta g k x := by
  rw [delta_eq_localDelta g k x (fun _ h ↦ hi h), (completed_spec g k x (fun _ h ↦ hi h)).2]

theorem delta_iso (hi : Function.Injective (i ≫ g)) (y : W) :
    delta g k y = delta (i ≫ g) k y := by
  have hs : Function.Surjective (i ≫ g) := Set.range_eq_univ.mp
    ((i ≫ g).isClosedMap.isClosed_range.dense_iff.mp (i ≫ g).denseRange)
  obtain ⟨x, rfl⟩ := hs y
  have hg : Function.Injective g := by
    intro a b h
    obtain ⟨a, rfl⟩ := i.surjective a
    obtain ⟨b, rfl⟩ := i.surjective b
    exact congrArg i (hi h)
  rw [delta_completed k _ hi, ← completedDelta_iso]
  exact delta_completed k g hg (i x)

theorem deltas_iso (hi : Function.Injective (i ≫ g)) :
    deltas g k = deltas (i ≫ g) k := by
  have he := funext (delta_iso k i g hi)
  unfold deltas
  have hs : (delta_finite_support g k).toFinset =
      (delta_finite_support (i ≫ g) k).toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, Function.mem_support, he]
  rw [hs, he]

theorem deltas_normalization [IsNormalScheme Z] (hi : Function.Injective g) :
    deltas g k = normalizationDeltas k W := by
  let j := W.fromSpecStalk (genericPoint W)
  let _ : j.normalization.Over (Spec (.of k)) := ⟨j.fromNormalization ≫ W ↘ Spec (.of k)⟩
  have : j.fromNormalization.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of k))
  obtain ⟨a, ha⟩ := normalization_iso g k
  have : a.hom.IsOver (Spec (.of k)) := by
    refine ⟨?_⟩
    change a.hom ≫ j.fromNormalization ≫ W ↘ Spec (.of k) = _
    rw [← Category.assoc, ha, comp_over]
  have he : a.hom ≫ j.fromNormalization = g := ha
  have H := deltas_iso k a.hom j.fromNormalization (by rwa [he])
  subst g
  exact H.symm

end Curves.Modification
