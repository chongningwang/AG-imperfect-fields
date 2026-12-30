/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilFrames

/-! # Comparing two pairs of frames via one common transition function -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Eff

universe u

namespace Pencil

variable {X : Scheme.{u}} {L M : InvertibleSheaf X}

theorem two_frames (U : Fin 2 → X.Opens) (cover : ⊤ ≤ iSup U)
    (s : ∀ i, Γ(L.obj, U i)) (t : ∀ i, Γ(M.obj, U i))
    (gen : ∀ i, Generates L (s i)) (gen' : ∀ i, Generates M (t i))
    (compat : ∀ (W : X.Opens) (l : W ⟶ U 0) (r : W ⟶ U 1), ∃ a : Γ(X, W),
      a • L.obj.presheaf.map l.op (s 0) = L.obj.presheaf.map r.op (s 1) ∧
      a • M.obj.presheaf.map l.op (t 0) = M.obj.presheaf.map r.op (t 1)) :
    Nonempty (L.obj ≅ M.obj) := by
  apply iso_of_ratios U cover s t gen gen'
  intro i j b hb
  by_cases eq : i = j
  · subst j
    have h : b = 1 := injective_smul_of_le_nonvanishingLocus
      ((gen i).restrict (homOfLE inf_le_left)) (hb.trans (one_smul _ _).symm)
    rw [h, one_smul]
  fin_cases i <;> fin_cases j
  · exact (eq rfl).elim
  · obtain ⟨a, ha, ha'⟩ := compat (U 0 ⊓ U 1) (homOfLE inf_le_left) (homOfLE inf_le_right)
    have h : b = a := injective_smul_of_le_nonvanishingLocus
      ((gen 0).restrict (homOfLE inf_le_left)) (hb.trans ha.symm)
    exact h.symm ▸ ha'
  · change Γ(X, U 1 ⊓ U 0) at b
    let l : U 1 ⊓ U 0 ⟶ U 0 := homOfLE inf_le_right
    let r : U 1 ⊓ U 0 ⟶ U 1 := homOfLE inf_le_left
    obtain ⟨a, ha, ha'⟩ := compat _ l r
    have h : b * a = 1 := by
      apply injective_smul_of_le_nonvanishingLocus ((gen 0).restrict l)
      dsimp only
      rw [mul_smul, ha, one_smul]
      exact hb
    change b • M.obj.presheaf.map r.op (t 1) = M.obj.presheaf.map l.op (t 0)
    rw [← ha', ← mul_smul, h, one_smul]
  · exact (eq rfl).elim

end Pencil

end Surfaces.Eff
