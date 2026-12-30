/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Curves.ConstantExtension

/-! # Modifications under extension of constants -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Modification

variable {V W V' W' : Scheme.{u}} {f : V ⟶ W} {g : V' ⟶ W'} {a : V' ⟶ V} {b : W' ⟶ W}
  (h : IsPullback g a b f)

include h in
theorem restrict_iso (U : W.Opens) [IsIso (f ∣_ U)] : IsIso (g ∣_ b ⁻¹ᵁ U) := by
  have he : g ⁻¹ᵁ (b ⁻¹ᵁ U) = a ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w]
  have H := Scheme.Hom.isPullback_resLE h (US := U) (UT := f ⁻¹ᵁ U) (UX := b ⁻¹ᵁ U)
    le_rfl le_rfl (UY := g ⁻¹ᵁ (b ⁻¹ᵁ U)) (by rw [he, inf_idem])
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_eq_morphismRestrict f] at H
  exact MorphismProperty.of_isPullback H.flip inferInstance

include h in
theorem baseChange [IsModification f] (ha : IsOpenMap a) (hb : IsOpenMap b) :
    IsModification g := by
  have : IsProper g := MorphismProperty.of_isPullback h.flip inferInstance
  obtain ⟨U, hu, hv, _⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  refine ⟨⟨b ⁻¹ᵁ U, hu.preimage hb, ?_, restrict_iso h U⟩⟩
  rw [← Scheme.Hom.comp_preimage, h.w, Scheme.Hom.comp_preimage]
  exact hv.preimage ha

end Curves.Modification

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {V W : Scheme.{u}} [V.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  (f : V ⟶ W) [f.IsOver (Spec (.of k))]

def extendMap : base k K V ⟶ base k K W :=
  pullback.lift (projection k K V ≫ f) (base k K V ↘ Spec (.of K))
    (by rw [Category.assoc, comp_over f (Spec (.of k))]; exact (square k K V).w)

instance extendMap_over : (extendMap k K f).IsOver (Spec (.of K)) :=
  ⟨pullback.lift_snd ..⟩

theorem extendMap_square :
    IsPullback (extendMap k K f) (projection k K V) (projection k K W) f := by
  refine .of_right ?_ (pullback.lift_fst ..) (square k K W).flip
  rw [comp_over f (Spec (.of k)), comp_over (extendMap k K f) (Spec (.of K))]
  exact (square k K V).flip

theorem extendMap_modification [IsModification f] : IsModification (extendMap k K f) := by
  apply Modification.baseChange (extendMap_square k K f)
  · exact (projection k K V).isOpenMap
  · exact (projection k K W).isOpenMap

end Curves.ConstantExtension
