/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors, The Ramification contributors
-/
module

public import Curves.PowerDescent
public import TauCeti.AlgebraicGeometry.Restrict
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Normalization.Modification

/-! # Power containment on affine charts and stalks of finite modifications -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.HasPowers

variable {X Y : Scheme.{u}} {p : ℕ}

/-- Stalk elements are fractions on an affine neighborhood. A unit downstairs
can be detected after applying the local homomorphism. -/
theorem stalk (f : Y ⟶ X) (x : Y) {U : X.Opens} (hx : f x ∈ U)
    (aff : IsAffineOpen (f ⁻¹ᵁ U)) (height : HasPowers p (f.app U).hom) :
    HasPowers p (f.stalkMap x).hom := by
  let V := f ⁻¹ᵁ U
  let y : V := ⟨x, hx⟩
  let _ := Y.presheaf.algebra_section_stalk y
  have := aff.isLocalization_stalk y
  let S := (aff.primeIdealOf y).asIdeal.primeCompl
  intro z
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj S z
  have unit := IsLocalization.map_units (Y.presheaf.stalk x) (show S from b)
  let g := Y.presheaf.germ V x hx
  let d := X.presheaf.germ U (f x) hx
  change z * g b.val = g a at hz
  change IsUnit (g b.val) at unit
  obtain ⟨u, hu⟩ := height a
  obtain ⟨v, hv⟩ := height b.val
  have map (r : Γ(X, U)) : (f.stalkMap x).hom (d r) = g ((f.app U).hom r) :=
    f.germ_stalkMap_apply U x hx r
  have hv' : (f.stalkMap x).hom (d v) = g b.val ^ p := by rw [map, hv, map_pow]
  have dv := isUnit_of_map_unit (f.stalkMap x).hom _ (hv'.symm ▸ unit.pow p)
  refine ⟨d u * ↑dv.unit⁻¹, (unit.pow p).mul_left_inj.mp ?_⟩
  rw [← mul_pow, hz, ← hv', ← map_mul, mul_assoc, dv.val_inv_mul, mul_one, map, hu, map_pow]

/-- A finite modification has the same rational functions on every nonempty affine open. -/
theorem chart [IsIntegral X] [IsIntegral Y] (ν : Y ⟶ X) [IsModification ν] [IsFinite ν]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] [Nonempty (ν ⁻¹ᵁ U)]
    {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (f : A →+* Γ(X, U)) (inj : Function.Injective f)
    (hp : 0 < p) (height : HasPowers p f) :
    HasPowers p ((ν.app U).hom.comp f) := by
  obtain ⟨V, hd, -, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := ν)
  obtain ⟨y, hy, hyV⟩ := hd.inter_open_nonempty U U.isOpen (Set.nonempty_coe_sort.mp ‹_›)
  obtain ⟨a, ha, hya⟩ := hU.exists_basicOpen_le (V := V) ⟨y, hyV⟩ hy
  let W := X.basicOpen a
  have : Nonempty W := ⟨⟨y, hya⟩⟩
  have : IsIso (ν ∣_ W) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) iso ha
  have : IsIso (ν.app W) := (isIso_morphismRestrict_iff_isIso_app ν (hU.basicOpen a)).mp ‹_›
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have le : W ≤ U := X.basicOpen_le a
  let σ := Y.presheaf.map (homOfLE (ν.preimage_mono le)).op ≫ inv (ν.app W) ≫
    X.germToFunctionField W
  have hs : Function.Injective σ :=
    (X.germToFunctionField_injective _).comp
      ((ConcreteCategory.bijective_of_isIso (inv (ν.app W))).1.comp
        (map_injective_of_isIntegral Y _))
  refine overring f _ σ.hom hs ?_ inj (ν.isIntegral_app U hU) hp height
  intro b
  have nat : ν.app U ≫ Y.presheaf.map (homOfLE (ν.preimage_mono le)).op =
      X.presheaf.map (homOfLE le).op ≫ ν.app W := (ν.naturality _).symm
  have eq : ν.app U ≫ σ = X.germToFunctionField U := by
    rw [reassoc_of% nat, IsIso.hom_inv_id_assoc]
    exact TopCat.Presheaf.germ_res _ _ _ _
  exact congr($eq b)

/-- A chart with power containment separates points in each fiber. -/
theorem eq_of_app (f : Y ⟶ X) {x y : Y} (he : f x = f y) {U : X.Opens}
    (hU : IsAffineOpen U) (hx : f x ∈ U) (aff : IsAffineOpen (f ⁻¹ᵁ U))
    (hp : 0 < p) (h : HasPowers p (f.app U).hom) : x = y := by
  have hy : f y ∈ U := he ▸ hx
  have eq : aff.primeIdealOf ⟨x, hx⟩ = aff.primeIdealOf ⟨y, hy⟩ := by
    apply comap_injective hp h
    rw [Scheme.Hom.app_eq_appLE]
    exact (IsAffineOpen.comap_primeIdealOf_appLE (f := f) U hU _ aff le_rfl
      (show x ∈ f ⁻¹ᵁ U from hx)).trans ((congrArg hU.primeIdealOf (Subtype.ext he)).trans
        (IsAffineOpen.comap_primeIdealOf_appLE (f := f) U hU _ aff le_rfl
          (show y ∈ f ⁻¹ᵁ U from hy)).symm)
  exact (aff.fromSpec_primeIdealOf ⟨x, hx⟩).symm.trans
    ((congrArg aff.fromSpec eq).trans (aff.fromSpec_primeIdealOf ⟨y, hy⟩))

variable {W : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [IsIntegral W] [IsIntegral Y]
  (r : W ⟶ X) [IsAffineHom r] [IsDominant r] (ν : Y ⟶ W) [IsFinite ν] [IsModification ν]

/-- On the preimages of affine opens of a normal base, power containment for the
projection to the base implies power containment for the modification itself. -/
theorem modification_app (hp : 0 < p) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty (ν ⁻¹ᵁ r ⁻¹ᵁ U)] (h : HasPowers p (r.app U).hom) :
    HasPowers p (ν.app (r ⁻¹ᵁ U)).hom := by
  obtain ⟨x, hx⟩ := Classical.arbitrary (ν ⁻¹ᵁ r ⁻¹ᵁ U)
  have : Nonempty (r ⁻¹ᵁ U) := ⟨⟨ν x, hx⟩⟩
  have : Nonempty U := ⟨⟨r (ν x), hx⟩⟩
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hU
  have inj : Function.Injective (r.app U).hom := by
    rw [Scheme.Hom.app_eq_appLE]
    exact r.appLE_injective_of_isDominant U _ le_rfl
  intro z
  obtain ⟨a, ha⟩ := chart ν (hU.preimage r) (r.app U).hom inj hp h z
  exact ⟨r.app U a, ha⟩

/-- The modification is injective on points and all p-th powers descend on stalks. -/
theorem modification (hp : 0 < p)
    (h : ∀ {U : X.Opens}, IsAffineOpen U → HasPowers p (r.app U).hom) :
    Function.Injective ν ∧ ∀ x, HasPowers p (ν.stalkMap x).hom := by
  suffices H : ∀ x : Y, (∀ y, ν x = ν y → x = y) ∧ HasPowers p (ν.stalkMap x).hom from
    ⟨fun x y ↦ (H x).1 y, fun x ↦ (H x).2⟩
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (r (ν x))) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : Nonempty (ν ⁻¹ᵁ r ⁻¹ᵁ U) := ⟨⟨x, hx⟩⟩
  have aff := hU.preimage r
  have powers := modification_app r ν hp hU (h hU)
  exact ⟨fun _ he ↦ eq_of_app ν he aff hx (aff.preimage ν) hp powers,
    stalk ν x hx (aff.preimage ν) powers⟩

section Constants

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e : ℕ} [ExpChar k p]
  [X.Over (Spec (.of k))] [W.Over (Spec (.of K))]
  (sq : IsPullback r (W ↘ Spec (.of K)) (X ↘ Spec (.of k)) (Spec.algebraMap k K))
  (hK : HasPowers (p ^ e) (algebraMap k K))

include sq hK in
omit [IsIntegral X] [IsNormalScheme X] [IsIntegral W] [IsAffineHom r] [IsDominant r] in
/-- On a base change, sections over the preimage of an affine open have their
q-th powers in the original ring of sections, for q equal to p^e. -/
theorem baseChange_app {U : X.Opens} (hU : IsAffineOpen U) :
    HasPowers (p ^ e) (r.app U).hom := by
  rw [Scheme.Hom.app_eq_appLE]
  exact pushout hK _ _ _
    (isPushout_baseRingToStructurePresheaf_app_of_flat sq hU.isCompact hU.isQuasiSeparated rfl)

include sq hK in
omit [IsIntegral X] [IsNormalScheme X] [IsIntegral W] [IsAffineHom r] [IsDominant r] in
/-- A change of constants of bounded purely inseparable exponent preserves the
underlying space, even when the new scheme is nonreduced. -/
theorem baseChange_homeomorph : IsHomeomorph r := by
  have hp := pow_pos (expChar_pos k p) e
  have : Surjective (Spec.algebraMap k K) := ⟨fun x ↦ ⟨Classical.arbitrary _,
    Subsingleton.elim _ _⟩⟩
  have : Surjective r := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsIntegralHom (Spec.algebraMap k K) := by
    have := hK.integral hp
    exact IsIntegralHom.SpecMap_iff.mpr (fun z ↦ Algebra.IsIntegral.isIntegral (R := k) (z : K))
  have : IsIntegralHom r := MorphismProperty.of_isPullback sq.flip inferInstance
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨r.continuous, r.isClosedMap, ?_, r.surjective⟩
  intro x y he
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (r x)) isOpen_univ
  replace hU : IsAffineOpen U := hU
  exact eq_of_app r he hU hx (hU.preimage r) hp (baseChange_app r sq hK hU)

include sq hK in
omit [IsAffineHom r] [IsDominant r] in
/-- The normalization of an integral change of constants of a normal scheme is
injective on points and its local rings satisfy the same power containment. -/
theorem of_baseChange :
    Function.Injective ν ∧ ∀ x, HasPowers (p ^ e) (ν.stalkMap x).hom := by
  have : Surjective (Spec.algebraMap k K) := ⟨fun x ↦ ⟨Classical.arbitrary _,
    Subsingleton.elim _ _⟩⟩
  have : Surjective r := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsAffineHom r := MorphismProperty.of_isPullback sq.flip inferInstance
  exact modification r ν (pow_pos (expChar_pos k p) e) (fun hU ↦ baseChange_app r sq hK hU)

end Constants

end Curves.HasPowers
