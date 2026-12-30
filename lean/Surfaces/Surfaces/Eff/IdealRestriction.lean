/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DivisorAction
public import Surfaces.Eff.FiniteProjection

/-! # Restriction to a closed subscheme and multiplication by its ideal -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory Functor.LaxMonoidal

namespace Surfaces.Eff

universe u

namespace CartierResidue

open FiniteDuality

variable {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules)

theorem action_app :
    (action I).app M = inc I ▷ M ≫ (λ_ M).hom := by rfl

theorem projection_unit :
    (λ_ M).hom ≫ (pullbackPushforwardAdjunction I.subschemeι).unit.app M =
      I.toPushforwardSubscheme ▷ M ≫ projection I.subschemeι M := by
  have e : I.toPushforwardSubscheme = ε (pushforward I.subschemeι) :=
    I.toPushforwardSubscheme_def.trans (pushforward_ε _).symm
  erw [e, projection, id_tensorHom, ← whisker_exchange_assoc,
    ← left_unitality, leftUnitor_naturality]

theorem action_zero :
    (action I).app M ≫ (pullbackPushforwardAdjunction I.subschemeι).unit.app M = 0 := by
  erw [action_app, Category.assoc, projection_unit, ← Category.assoc, ← comp_whiskerRight]
  have z : inc I ≫ I.toPushforwardSubscheme = 0 := I.sheafι_toPushforwardSubscheme
  rw [z, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

theorem action_exact [M.IsQuasicoherent] :
    (ShortComplex.mk _ _ (action_zero I M)).Exact := by
  let S := ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme
  have ex : (S.map (tensorRight M)).Exact :=
    I.shortExact_toPushforwardSubscheme.exact.map_of_epi_of_preservesCokernel _
      I.shortExact_toPushforwardSubscheme.epi_g inferInstance
  refine ShortComplex.exact_of_iso (S₁ := S.map (tensorRight M))
    (ShortComplex.isoMk (Iso.refl _) (λ_ M)
    (asIso (projection I.subschemeι M)) ?_ ?_) ex
  · exact (Category.id_comp _).trans (action_app I M)
  · exact projection_unit I M

theorem supported [M.IsQuasicoherent] (z : (action I).app M = 0) :
    IsIso ((pullbackPushforwardAdjunction I.subschemeι).unit.app M) := by
  have : Mono ((pullbackPushforwardAdjunction I.subschemeι).unit.app M) :=
    (action_exact I M).mono_g z
  have := closed_restriction_epi I.subschemeι M
  exact isIso_of_mono_of_epi _


theorem action_tensor :
    (action I).app (I.sheaf ⊗ M) = I.sheaf ◁ (action I).app M := by
  let L := I.sheaf
  let f : L ⟶ 𝟙_ X.Modules := inc I
  have : Mono f := show Mono I.sheafι from inferInstance
  have e : f ▷ L ≫ (λ_ L).hom = L ◁ f ≫ (ρ_ L).hom := by
    rw [← cancel_mono f, Category.assoc, Category.assoc, ← leftUnitor_naturality,
      ← rightUnitor_naturality, ← whisker_exchange_assoc, unitors_equal]
  change f ▷ (L ⊗ M) ≫ (λ_ (L ⊗ M)).hom = L ◁ (f ▷ M ≫ (λ_ M).hom)
  rw [← cancel_epi (α_ L L M).hom, ← associator_naturality_left_assoc,
    ← leftUnitor_whiskerRight, ← comp_whiskerRight, e, comp_whiskerRight,
    whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle]

variable {G : X.Modules ⥤ X.Modules} (adj : tensorLeft I.sheaf ⊣ G)

theorem counit_inclusion :
    adj.counit.app M ≫ inclusion I adj M = (action I).app (G.obj M) := by
  apply (adj.homEquiv _ _).symm.injective
  erw [Adjunction.homEquiv_naturality_left_symm, inclusion, Equiv.symm_apply_apply,
    Adjunction.homEquiv_counit, (action I).naturality, Functor.id_map]
  exact congrArg (· ≫ adj.counit.app M) (action_tensor I (G.obj M))

theorem inclusion_exact [(G.obj M).IsQuasicoherent] [IsIso (adj.counit.app M)] :
    ∃ z : inclusion I adj M ≫
        (pullbackPushforwardAdjunction I.subschemeι).unit.app (G.obj M) = 0,
      (ShortComplex.mk _ _ z).Exact := by
  have z : inclusion I adj M ≫
      (pullbackPushforwardAdjunction I.subschemeι).unit.app (G.obj M) = 0 := by
    erw [← cancel_epi (adj.counit.app M), ← Category.assoc, counit_inclusion,
      action_zero, Limits.comp_zero]
  refine ⟨z, ShortComplex.exact_of_iso (S₁ := ShortComplex.mk _ _ (action_zero I (G.obj M)))
    (ShortComplex.isoMk (asIso (adj.counit.app M)) (Iso.refl _) (Iso.refl _) ?_ ?_)
    (action_exact I (G.obj M))⟩
  · exact (counit_inclusion I M adj).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end CartierResidue

end Surfaces.Eff
