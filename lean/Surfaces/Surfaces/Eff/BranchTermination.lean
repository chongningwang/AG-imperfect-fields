/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TripleRoot
public import Surfaces.Eff.FiniteDoublePoints
import all Surfaces.Red.Statements
import TauCeti.FieldTheory.IsSepClosed

/-! # Termination along a branch and the regular case of Red -/

public section

open IsLocalRing

namespace Surfaces.Eff
namespace DoublePoint

open QuadraticTransform

universe u

variable {R : Type u} [CommRing R]

local notation "𝔪" => maximalIdeal R

variable {k : Type u} [Field k] [Infinite k] [IsRegularLocalRing R]
    {x y z f a b d r : R}

theorem Persistent.tails (h : Persistent x f) (l : Live k f) (n : ℕ) : Tail x f n := by
  induction n generalizing R with
  | zero => exact .stop _ _ l.square
  | succ n ih =>
    obtain ⟨T,_,_,g,t,L,H,scale,nz,eq⟩ := h.step l
    exact .step g scale nz eq (ih H L)

theorem Live.impossible (l : Live k f) : False := by
  obtain ⟨T,_,_,w,t,L,H⟩ := l.reaches_persistent
  obtain ⟨N,bound⟩ := L.bound
  have tail := H.tails L N
  obtain ⟨y,z,_,_,_,_,gen,_⟩ := H
  exact (lt_irrefl N) (bound w (gen ▸ Ideal.subset_span (by simp)) N tail)

theorem branch_termination {p : ℕ} [CharP k p] (hp : 2 < p) (s : ℕ → StalkClass.{u})
    (steps : ∀ j, DoublePointStep k (s (j + 1)) (s j)) : False := by
  have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le k p hp.le⟩
  obtain ⟨R,_,_,_,_,f,dim,_,_,_,par,_⟩ := (steps 0).bounded_quadratic_equation p
  have l : Live k f :=
    ⟨dim, ⟨inferInstance, inferInstance⟩, ⟨p, inferInstance, inferInstance, hp⟩, s, par, steps⟩
  exact l.impossible

end DoublePoint

open AlgebraicGeometry Surfaces.Red

universe u

/-- Red, Theorem 1.2. The regular case needs no resolution hypothesis. -/
theorem regularCase {k : Type u} [Field k] {X : Scheme.{u}} {p : ℕ} [CharP k p]
    [X.Over (Spec (.of k))] : RegularCase k X p := by
  intro hp
  refine regularCase_of_branch_termination (k := k) (X := X) (p := p) ?_ hp
  intro K _ _ _
  exact DoublePoint.branch_termination (k := K) (p := p) (by omega)

end Surfaces.Eff
