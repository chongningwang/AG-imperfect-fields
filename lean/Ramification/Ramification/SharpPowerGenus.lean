/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpPowers
public import Ramification.SharpDeltas
public import Curves.PowerGenus
public import Curves.LineRegular
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-! # Genus zero for the first normalized twist -/

@[expose] public section
noncomputable section

open IntermediateField TauCeti
open Curves

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

variable {E : Type u} [Field E] [Algebra k E]

theorem first_power_genus [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    {a : k} (he : 0 < e) (h : First a p e E) : genus k (relativePowers k E (p ^ e)) = 0 := by
  obtain ⟨x, y, ht, hy, hg, _⟩ := first_generators h
  rw [first_power_field he ht hy hg]
  let i := RatFunc.algEquivOfTranscendental _ (ht.pow (pow_pos (Fact.out : p.Prime).pos (e - 1)))
  exact (genus_eq_of_ringEquiv (RingEquiv.refl k) i.toRingEquiv i.commutes).trans
    (genus_ratFunc k)

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover

attribute [local instance] line_regular

theorem Source.first_twist_genus (s : Source k p e) {a : k} (he : 0 < e)
    (h : First a p e s.E) (d : SeparableFactor k s.cover) :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    d.Z.genus k = 0 := by
  intro _ _ _
  have := s.first_geometric he h
  exact (SeparableFactor.power_genus d (p := p) (e := e) s.degrees.2.1
    (lineEquiv k s.E)).trans (first_power_genus he h)

end Ramification.Sharp
