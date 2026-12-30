/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpGenus
public import TauCeti.FieldTheory.Separable.Regular

/-! # Geometric integrality of the second function field -/

@[expose] public section
noncomputable section

open IntermediateField TauCeti
open scoped TensorProduct

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

variable {E : Type u} [Field E] [Algebra k E]

omit [Fact p.Prime] in
theorem separating_artin {u w : E} (hw : w ^ p - w = u + (u ^ (p ^ e - 1))⁻¹)
    (hg : adjoin (adjoin k {u}) {w} = ⊤) : IsGalois (adjoin k {u}) E := by
  let v : adjoin k {u} := ⟨u, subset_adjoin k _ (Set.mem_singleton _)⟩
  have h : w ^ p - w = algebraMap (adjoin k {u}) E (v + (v ^ (p ^ e - 1))⁻¹) := by
    rw [map_add, map_inv₀, map_pow]
    exact hw
  have : CharP (adjoin k {u}) p :=
    charP_of_injective_algebraMap (algebraMap k (adjoin k {u})).injective p
  exact TauCeti.ArtinSchreier.isGalois h hg

variable [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]

theorem second_domain (he : 0 < e) (h : Second k p e E)
    (A : Type*) [CommRing A] [IsDomain A] [Algebra k A] : IsDomain (E ⊗[k] A) := by
  obtain ⟨u, w, _, hw, _, hg⟩ := second_generators h
  have := separating_artin hw hg
  exact isDomain_tensorProduct_of_separating (x := u) (second_invariants he h).1 A

end Ramification.Sharp
