/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RelativePowers

/-! # Generators and transport for relative power fields -/

@[expose] public section

open IntermediateField

namespace Curves

variable {k E F : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]

theorem relativePowers_map (i : E ≃ₐ[k] F) (q : ℕ) :
    (relativePowers k E q).map i.toAlgHom = relativePowers k F q := by
  rw [relativePowers, relativePowers, adjoin_map]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_range, AlgEquiv.coe_toAlgHom]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨i x, (map_pow i x q).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨i.symm x ^ q, ⟨_, rfl⟩, by rw [map_pow, i.apply_symm_apply]⟩

noncomputable def relativePowersEquiv (i : E ≃ₐ[k] F) (q : ℕ) :
    relativePowers k E q ≃ₐ[k] relativePowers k F q :=
  ((relativePowers k E q).equivMap i.toAlgHom).trans (equivOfEq (relativePowers_map i q))

theorem relativePowers_generators {S : Set E} (hg : adjoin k S = ⊤)
    (p : ℕ) [ExpChar E p] (e : ℕ) :
    relativePowers k E (p ^ e) = adjoin k ((fun x : E ↦ x ^ p ^ e) '' S) := by
  let L := adjoin k ((fun x : E ↦ x ^ p ^ e) '' S)
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    change x ^ p ^ e ∈ L
    have h : x ∈ adjoin k S := by rw [hg]; trivial
    induction h using IntermediateField.adjoin_induction with
    | mem x hx => exact subset_adjoin _ _ ⟨x, hx, rfl⟩
    | algebraMap c => exact pow_mem (L.algebraMap_mem c) _
    | add _ _ _ _ hx hy => rw [add_pow_expChar_pow]; exact L.add_mem hx hy
    | inv _ _ hx => rw [inv_pow]; exact L.inv_mem hx
    | mul _ _ _ _ hx hy => rw [mul_pow]; exact L.mul_mem hx hy
  · exact adjoin_le_iff.mpr ((Set.image_subset_range _ _).trans (subset_adjoin _ _))

theorem relativePowers_pair {x y : E} (hg : adjoin k {x, y} = ⊤)
    (p : ℕ) [ExpChar E p] (e : ℕ) :
    relativePowers k E (p ^ e) = adjoin k {x ^ p ^ e, y ^ p ^ e} := by
  rw [relativePowers_generators hg, Set.image_insert_eq, Set.image_singleton]

end Curves
