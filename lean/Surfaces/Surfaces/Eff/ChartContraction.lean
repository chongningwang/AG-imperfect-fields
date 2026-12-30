/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CartierMultiplication
public import Surfaces.Eff.RationalIdeal
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-! # Contracting total transforms on an affine chart -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Scheme.IdealSheafData
open Surfaces.Red

namespace Surfaces.Eff

universe u

variable {X Y : Scheme.{u}}

theorem restrict_ideal_one (I : X.IdealSheafData) (V : X.Opens)
    (van : Subsingleton (Cohomology (I.sheaf.restrict V.ι) 1)) :
    Subsingleton (Cohomology (I.comap V.ι).sheaf 1) := by
  let e := (restrictFunctorIsoPullback V.ι).app I.sheaf ≪≫ asIso (I.pullbackSheafHom V.ι)
  exact @Equiv.subsingleton _ _
    ((cohomologyFunctor _ 1).mapIso e.symm).addCommGroupIsoToAddEquiv.toEquiv van

theorem restrict_ideal_mem (I : X.IdealSheafData) (V : X.Opens) (s : Γ(X, V)) :
    V.ι.appLE V ⊤ (by simp) s ∈ (I.comap V.ι).sections ⊤ ↔ s ∈ I.sections V := by
  constructor
  · intro h
    refine I.mem_sections_of_forall_exists fun x hx ↦ ?_
    obtain ⟨W, aff, mem, _⟩ := exists_isAffineOpen_mem_and_subset
      (show (⟨x, hx⟩ : V.toScheme) ∈ (⊤ : V.toScheme.Opens) from trivial)
    have ha := map_mem_ideal h ⟨W, aff⟩ W.leTop
    rw [ideal_comap_of_isOpenImmersion, Ideal.mem_comap] at ha
    change (V.ι.appIso W).inv (V.toScheme.presheaf.map W.leTop.op
      (V.ι.appLE V ⊤ _ s)) ∈ _ at ha
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Category.assoc, Scheme.Hom.appLE_map, Scheme.Hom.appLE_appIso_inv] at ha
    refine ⟨V.ι ''ᵁ W, homOfLE (V.ι_image_le W), V.mem_ι_image_iff.mpr mem, ?_⟩
    exact (I.sections_eq_ideal ⟨_, aff.image_of_isOpenImmersion V.ι⟩).symm ▸ ha
  exact fun h ↦ (I.comap V.ι).map_mem_sections (homOfLE (by simp : ⊤ ≤ V.ι ⁻¹ᵁ V))
    (I.app_mem_sections_comap V.ι h)

variable (f : X ⟶ Y) (U : Y.affineOpens)

noncomputable def chartMap :
    Γ(Y, U.val) ⟶ Γ((f ⁻¹ᵁ U.val).toScheme, ⊤) :=
  ((f ⁻¹ᵁ U.val).ι ≫ f).appLE U.val ⊤ (by simp)

theorem chartMap_iso [IsContraction f] : IsIso (chartMap f U) := by
  unfold chartMap
  rw [Scheme.Hom.comp_appLE]
  have e : ∀ V : X.Opens, V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
    intro V
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  rw [e]
  have := IsContraction.isIso_app (f := f) U.val
  infer_instance

theorem contracted_mem [QuasiCompact f] (J : X.IdealSheafData) (a : Γ(Y, U.val)) :
    a ∈ (J.map f).ideal U ↔
    chartMap f U a ∈ (J.comap (f ⁻¹ᵁ U.val).ι).sections ⊤ := by
  rw [chartMap, Scheme.Hom.comp_appLE, ConcreteCategory.comp_apply, restrict_ideal_mem,
    Scheme.IdealSheafData.map, Scheme.Hom.ker_apply, RingHom.mem_ker, mem_sections_iff]
  rfl

open CartierMultiplication

theorem chart_generators (I : Y.IdealSheafData) {ι : Type u} (x : ι → Γ(Y, U.val))
    (gen : Ideal.span (Set.range x) = I.ideal U)
    (V : (f ⁻¹ᵁ U.val).toScheme.affineOpens) :
    Ideal.span (Set.range (res V.val ∘ (fun i ↦ chartMap f U (x i)))) =
      ((I.comap f).comap (f ⁻¹ᵁ U.val).ι).ideal V := by
  rw [← comap_comp, ideal_comap_of_le _ _ U V (by simp), ← gen, Ideal.map_span,
    ← Set.range_comp]
  congr 2
  funext i
  simp only [Function.comp_apply, res, chartMap]
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]

end Surfaces.Eff
