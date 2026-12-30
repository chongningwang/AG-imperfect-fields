/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FieldJ2
public import Surfaces.Eff.LocalDescent
import TauCeti.FieldTheory.IsSepClosed

/-! # Isolated singularities on rational models over arbitrary fields -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem singularSet_closed_of_field (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    IsClosed (singularSet X) := by
  have := FieldJ2.field_isJ2 k
  exact singularSet_closed f

theorem RationalModel.finite_singularities {f : X ⟶ Spec (.of k)} (h : RationalModel f) :
    (singularSet X).Finite := by
  have := FieldJ2.field_isJ2 k
  exact h.singular_finite

/-- One can work in an affine neighbourhood with just the chosen singular point. -/
theorem RationalModel.isolate_singular {f : X ⟶ Spec (.of k)} (h : RationalModel f)
    (x : X) (bad : x ∈ singularSet X) :
    ∃ U : X.affineOpens, (U.val : Set X) ∩ singularSet X = {x} := by
  let S := singularSet X \ {x}
  have fin : S.Finite := h.finite_singularities.subset Set.sdiff_subset
  have cl : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact fin.isClosed_biUnion fun y hy ↦ h.singular_closed y hy.1
  let V : X.Opens := ⟨Sᶜ, cl.isOpen_compl⟩
  have mem : x ∈ V := fun hx ↦ hx.2 rfl
  obtain ⟨U, aff, hx, le⟩ := exists_isAffineOpen_mem_and_subset mem
  refine ⟨⟨U, aff⟩, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hx, bad⟩)⟩
  intro y hy
  exact not_not.mp fun ne ↦ le hy.1 ⟨hy.2, ne⟩

theorem finiteDoublePoints (k : Type u) [Field k] : FiniteDoublePoints k :=
  fun _ _ h _ _ ↦ h.finite_singularities

theorem doublePointDescent_of_branch_termination [Infinite k]
    (stop : ∀ s : ℕ → StalkClass.{u}, (∀ n, DoublePointStep k (s (n + 1)) (s n)) → False) :
    DoublePointDescent k :=
  doublePointDescent_of_no_branch (finiteDoublePoints k) stop

/-- Only termination along a single branch remains as a resolution input. -/
theorem regularCase_of_branch_termination {p : ℕ} [CharP k p] [X.Over (Spec (.of k))]
    (stop : ∀ (K : Type u) [Field K] [CharP K p] [IsSepClosed K],
      ∀ s : ℕ → StalkClass.{u}, (∀ n, DoublePointStep K (s (n + 1)) (s n)) → False) :
    RegularCase k X p :=
  regularCase_of_no_double_point_branch (fun K _ _ _ ↦ finiteDoublePoints K) stop

end Surfaces.Eff
