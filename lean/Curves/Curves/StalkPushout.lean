/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerCharts
public import Curves.ConstantExtension

/-! # Purely inseparable base change commutes with stalks -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.HasPowers

variable {q : ℕ}

theorem localize {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra S T]
    {f : R →+* S} (hq : 0 < q) (h : HasPowers q f)
    (P : Ideal S) [P.IsPrime] [IsLocalization P.primeCompl T] :
    IsLocalization ((P.comap f).primeCompl.map f) T := by
  refine (IsLocalization.iff_of_le_of_exists_dvd _ P.primeCompl ?_ ?_).mpr ‹_›
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro y hy
    obtain ⟨x, hx⟩ := h y
    exact ⟨y ^ q, ⟨x, show f x ∈ P.primeCompl from hx.symm ▸ P.primeCompl.pow_mem hy q, hx⟩,
      dvd_pow_self _ hq.ne'⟩

theorem germ_pushout {X Y : Scheme.{u}} (f : Y ⟶ X) (x : Y) {U : X.Opens}
    (hx : f x ∈ U) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (hq : 0 < q) (h : HasPowers q (f.app U).hom) :
    IsPushout (f.app U) (X.presheaf.germ U (f x) hx)
      (Y.presheaf.germ _ x hx) (f.stalkMap x) := by
  let y : f ⁻¹ᵁ U := ⟨x, hx⟩
  let z : U := ⟨f x, hx⟩
  let _ := Y.presheaf.algebra_section_stalk y
  let _ := X.presheaf.algebra_section_stalk z
  have := hV.isLocalization_stalk y
  have := hU.isLocalization_stalk z
  have ht : IsLocalization ((hU.primeIdealOf z).asIdeal.primeCompl.map (f.app U).hom)
      (Y.presheaf.stalk x) := by
    rw [Scheme.Hom.app_eq_appLE] at h ⊢
    have he := IsAffineOpen.comap_primeIdealOf_appLE (f := f) U hU _ hV le_rfl
      (show x ∈ f ⁻¹ᵁ U from hx)
    rw [show hU.primeIdealOf z = _ from he.symm]
    exact localize hq h _
  exact CommRingCat.isPushout_of_isLocalization (f.app U).hom (f.stalkMap x).hom
    (RingHom.ext (f.germ_stalkMap_apply U x hx)) (hU.primeIdealOf z).asIdeal.primeCompl

end Curves.HasPowers

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))]

theorem constants_germ {U : X.Opens} (x : X) (hx : x ∈ U) :
    (X.baseRingToStructurePresheaf k).app (.op U) ≫ X.presheaf.germ U x hx =
      CommRingCat.ofHom (algebraMap k (X.presheaf.stalk x)) := by
  let y : U := ⟨x, hx⟩
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (.op U)).hom.toAlgebra
  let _ := X.presheaf.algebra_section_stalk y
  have := Scheme.isScalarTower_base_section_stalk k X y
  exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k Γ(X, U)
    (X.presheaf.stalk y)).symm

variable {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))

include hK in
theorem stalk_pushout (x : base k K X) :
    IsPushout (CommRingCat.ofHom (algebraMap k (X.presheaf.stalk (projection k K X x))))
      (CommRingCat.ofHom (algebraMap k K)) ((projection k K X).stalkMap x)
      (CommRingCat.ofHom (algebraMap K ((base k K X).presheaf.stalk x))) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (projection k K X x))
  have : IsAffineHom (projection k K X) :=
    MorphismProperty.of_isPullback (square k K X).flip inferInstance
  have a := isPushout_baseRingToStructurePresheaf_app_of_flat (square k K X)
    hU.isCompact hU.isQuasiSeparated rfl
  have b := HasPowers.germ_pushout (projection k K X) x hx hU (hU.preimage _)
    (pow_pos (expChar_pos k p) e) (HasPowers.baseChange_app _ (square k K X) hK hU)
  rw [Scheme.Hom.app_eq_appLE] at b
  have c := a.paste_horiz b.flip
  erw [constants_germ, constants_germ K (base k K X) x (U := projection k K X ⁻¹ᵁ U) hx] at c
  exact c

open scoped TensorProduct

include hK in
def stalkTensor (x : base k K X) :
    (K ⊗[k] (X.presheaf.stalk (projection k K X x))) ≃ₐ[K]
      ((base k K X).presheaf.stalk x) :=
  let a := CommRingCat.isPushout_tensorProduct k K (X.presheaf.stalk (projection k K X x))
  let b := (stalk_pushout k K X hK x).flip
  { (a.isoIsPushout _ _ b).commRingCatIsoToRingEquiv with
    commutes' := fun r ↦ by
      have he := IsPushout.inl_isoIsPushout_hom _ _ a b
      exact congr($he r) }

include hK in
theorem projection_powers (x : base k K X) :
    HasPowers (p ^ e) ((projection k K X).stalkMap x).hom := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (projection k K X x))
  have : IsAffineHom (projection k K X) :=
    MorphismProperty.of_isPullback (square k K X).flip inferInstance
  exact HasPowers.stalk _ x hx (hU.preimage _)
    (HasPowers.baseChange_app _ (square k K X) hK hU)

end Curves.ConstantExtension
