/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ContractedSurface
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cokernel
import Surfaces.Red.Birational
import Surfaces.Eff.Modification
import TauCeti.RingTheory.CohenMacaulay.Normal
import Surfaces.Red.Models.Contractions.Modification
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Finite

/-! # Conductors in a tower of normalizations -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Scheme.IdealSheafData

namespace Surfaces.Geonormal
open PointSequence

universe u
variable {X Y Z W : Scheme.{u}}

/-- If the top map is schematically dominant, multiplying into the bottom
ring on the whole tower implies the same condition on the intermediate ring. -/
theorem conductor_comp_le (a : Z ⟶ W) (b : W ⟶ X) [IsFinite a] [IsFinite b]
    [IsSchemeTheoreticallyDominant a] : (a ≫ b).conductor ≤ b.conductor := by
  intro U r hr
  rw [Scheme.Hom.mem_conductor_ideal_iff] at hr ⊢
  intro s
  obtain ⟨t, ht⟩ := hr (a.app _ s)
  refine ⟨t, a.app_injective _ ?_⟩
  rw [map_mul]
  exact ht

/-- Conductor ideal on the source of a finite map. -/
abbrev sourceConductor (a : Y ⟶ X) [IsFinite a] := a.conductor.comap a

theorem conductor_tower_le {a : Z ⟶ W} {b : W ⟶ X} {v : W ⟶ Y}
    {T : Scheme.{u}} {r : Y ⟶ T} {s : X ⟶ T} [IsFinite r] [Flat s]
    [IsFinite a] [IsFinite b] [IsSchemeTheoreticallyDominant a]
    (sq : IsPullback v b r s) :
    sourceConductor (a ≫ b) ≤ (sourceConductor r).comap (a ≫ v) := by
  have h := comap_mono (a ≫ b) (conductor_comp_le a b)
  dsimp only at h
  rw [Scheme.Hom.conductor_eq_comap_of_isPullback sq, ← comap_comp,
    Category.assoc, ← sq.w, ← Category.assoc] at h
  simp only [sourceConductor, comap_comp] at h ⊢
  exact h

/-- The divisorial part of the ideal is (p−1)C. A local generator is
specified only at the generic point of each prime divisor. -/
def HasConductorOrders [IsIntegral Y] [IsLocallyNoetherian Y] (I : Y.IdealSheafData) (p : ℕ)
    (C : SchemeWeilDivisor Y) : Prop :=
  ∀ i : CodimensionOnePoint Y, ∃ a : Y.presheaf.stalk (i : Y), a ≠ 0 ∧
    I.stalkIdeal i = Ideal.span {a} ∧
    Y.ord (algebraMap _ Y.functionField a) (i : Y) = ((p - 1 : ℕ) : ℤ) * C i

section Orders
variable [IsIntegral Z] [IsIntegral Y] [IsNormalScheme Z] [IsNormalScheme Y]
  [IsNoetherian Z] [IsNoetherian Y] {p : ℕ}

omit [IsNormalScheme Z] in
theorem ord_le_of_dvd (i : CodimensionOnePoint Z) {a b : Z.presheaf.stalk (i : Z)}
    (hb : b ≠ 0) (dvd : a ∣ b) :
    Z.ord (algebraMap _ Z.functionField a) (i : Z) ≤
      Z.ord (algebraMap _ Z.functionField b) (i : Z) := by
  obtain ⟨t, rfl⟩ := dvd
  have ha := Scheme.algebraMap_functionField_ne_zero (left_ne_zero_of_mul hb)
  have ht := Scheme.algebraMap_functionField_ne_zero (right_ne_zero_of_mul hb)
  rw [map_mul, Scheme.ord_mul ha ht]
  exact le_add_of_nonneg_right
    (Scheme.ord_algebraMap_stalk_nonneg i.property (specializes_refl _) t)

theorem compare_of_conductor_le (g : Z ⟶ Y) [IsDominant g]
    (j : CodimensionOnePoint Z → CodimensionOnePoint Y)
    (image : ∀ i : CodimensionOnePoint Z, g i = j i) (hp : 1 < p)
    {I : Y.IdealSheafData} {J : Z.IdealSheafData} (le : J ≤ I.comap g)
    {C : SchemeWeilDivisor Y} {D : SchemeWeilDivisor Z}
    (first : HasConductorOrders I p C) (last : HasConductorOrders J p D) :
    ConductorComparison g j C D := by
  intro i u hu
  obtain ⟨e, _, scale⟩ := order_scale g i (j i) (image i)
  obtain ⟨b, hb, eb, ob⟩ := last i
  have sub := stalkIdeal_mono le (i : Z)
  rw [eb, stalkIdeal_comap] at sub
  have eq : ∃ a : Y.presheaf.stalk (g i), I.stalkIdeal (g i) = Ideal.span {a} ∧
      Y.ord (algebraMap _ Y.functionField a) (j i : Y) = ((p - 1 : ℕ) : ℤ) * C (j i) := by
    rw [image]
    obtain ⟨a, -, ea, oa⟩ := first (j i)
    exact ⟨a, ea, oa⟩
  obtain ⟨a, ea, oa⟩ := eq
  rw [ea, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton] at sub
  have h := ord_le_of_dvd i hb sub
  rw [← g.functionFieldMap_algebraMap_stalk, scale, oa, ob, mul_left_comm] at h
  rw [scale, hu]
  exact le_of_mul_le_mul_left h (by omega)

end Orders

variable {k K : Type u} [Field k] [Field K]

/-- On an integral base change the reduction in NormalizedChange is an isomorphism. -/
theorem normalized_modification {f : X ⟶ Spec (.of k)} [IsProper f]
    {g : Spec (.of K) ⟶ Spec (.of k)} (N : NormalizedChange K g f)
    [IsReduced (pullback f g : Scheme)] : IsModification N.π := by
  let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds (pullback f g : Scheme))
  have : Surjective I.subschemeι := by
    constructor
    rw [← Set.range_eq_univ, I.range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have := isIso_of_isClosedImmersion_of_surjective I.subschemeι
  obtain ⟨hi, e, eq⟩ := N.presentation
  have : IsFinite (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (I.subschemeι ≫ pullback.snd f g)
  have := N.integral
  rw [eq]
  infer_instance

section Change
variable [Algebra k K] {r : Y ⟶ X} {f : X ⟶ Spec (.of k)}

/-- The intermediate finite map after extending the ground field. -/
abbrev scalarMap (r : Y ⟶ X) (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K] :=
  (IsPullback.of_hasPullback f (Spec.algebraMap k K)).lift
    (pullback.fst (r ≫ f) (Spec.algebraMap k K) ≫ r)
    (pullback.snd (r ≫ f) (Spec.algebraMap k K)) (by rw [Category.assoc, pullback.condition])

theorem scalarSquare (r : Y ⟶ X) (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K] :
    IsPullback (pullback.fst (r ≫ f) (Spec.algebraMap k K)) (scalarMap r f K)
      r (pullback.fst f (Spec.algebraMap k K)) :=
  (IsPullback.of_hasPullback (r ≫ f) (Spec.algebraMap k K)).of_bot'
    (IsPullback.of_hasPullback f (Spec.algebraMap k K))

instance scalarMap_finite [IsFinite r] : IsFinite (scalarMap r f K) :=
  MorphismProperty.of_isPullback (scalarSquare r f K) inferInstance

/-- A modification of a geometrically reduced integral variety remains
geometrically reduced, by the function field criterion. -/
theorem modification_reduced [IsIntegral X] [IsIntegral Y] [IsModification r]
    (red : GeometricallyReduced f) : GeometricallyReduced (r ≫ f) := by
  let _ : X.Over (Spec (.of k)) := ⟨f⟩
  let _ : Y.Over (Spec (.of k)) := ⟨r ≫ f⟩
  have : r.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact (reduced_birational (Modification.equiv k r)).mpr red

theorem normalized_conductor_le [IsIntegral X] [IsIntegral Y] [IsProper f]
    [IsFinite r] [IsModification r] (red : GeometricallyReduced f)
    (M : NormalizedChange K (Spec.algebraMap k K) (r ≫ f)) [IsFinite M.π] :
    sourceConductor (M.π ≫ scalarMap r f K) ≤
      (sourceConductor r).comap (M.π ≫ pullback.fst (r ≫ f) (Spec.algebraMap k K)) := by
  have := pullback_of_geometrically
    (modification_reduced (r := r) red).geometrically_isReduced K (Spec.algebraMap k K)
  have := M.integral
  have := normalized_modification M
  have := IsSchemeTheoreticallyDominant.of_isDominant M.π
  exact conductor_tower_le (scalarSquare r f K)

end Change

section Detection
variable {p : ℕ} [IsIntegral Y] [IsNoetherian Y] [IsNormalScheme Y]
  {I : Y.IdealSheafData} {C : SchemeWeilDivisor Y}

omit [IsNormalScheme Y] in
theorem HasConductorOrders.effective (ord : HasConductorOrders I p C) (hp : 1 < p) : 0 ≤ C := by
  intro i
  obtain ⟨a, -, -, eq⟩ := ord i
  have pos := Scheme.ord_algebraMap_stalk_nonneg i.property (specializes_refl _) a
  rw [eq] at pos
  exact nonneg_of_mul_nonneg_right pos (by omega)

theorem HasConductorOrders.outside (ord : HasConductorOrders I p C) (zero : C = 0)
    (i : CodimensionOnePoint Y) : (i : Y) ∉ I.support := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨a, ne, eq, val⟩ := ord i
  have unit : IsUnit a := by
    by_contra bad
    have low := (Scheme.mem_maximalIdeal_iff_one_le_ord ne).mp bad
    rw [val, zero, Finsupp.zero_apply, mul_zero] at low
    omega
  rw [mem_support_iff_stalkIdeal_ne_top, eq, Ideal.span_singleton_eq_top.mpr unit]
  simp

omit [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y] in
/-- A finite modification from a normal scheme is an isomorphism near
every point outside the conductor support. -/
theorem normal_stalk_off_conductor [IsIntegral X] (r : Y ⟶ X) [IsFinite r]
    [IsModification r] {x : X} (out : x ∉ r.conductor.support) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  have := IsSchemeTheoreticallyDominant.of_isDominant r
  change x ∉ (r.conductor.support : Set X) at out
  rw [r.support_conductor_eq_centre, r.mem_centre_iff] at out
  push Not at out
  obtain ⟨U, mem, iso⟩ := out
  have := IsNormalScheme.of_isOpenImmersion (inv (r ∣_ U) ≫ (r ⁻¹ᵁ U).ι)
  exact ((U.ι.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion ⟨x, mem⟩).mpr
    (isNormalScheme_iff_forall_stalk.mp this _)).2

/-- A zero divisorial conductor forces normality on a finite flat cover
of a Cohen–Macaulay scheme, by Serre's criterion. -/
theorem normal_of_conductor_zero [IsIntegral X] [IsLocallyNoetherian X]
    [W.IsCohenMacaulay] (f : X ⟶ W) [IsFinite f] [Flat f]
    (r : Y ⟶ X) [IsFinite r] [IsModification r]
    (ord : HasConductorOrders (sourceConductor r) p C) (zero : C = 0) :
    IsNormalScheme X := by
  apply normal_of_finite_flat f
  intro x
  apply normal_stalk_off_conductor r
  obtain ⟨y, hy⟩ := r.surjective (x : X)
  have le := FieldLimit.coheight_le (g := r) y
  rw [hy, x.property] at le
  have cod : Order.coheight y = 1 := by
    apply le.antisymm
    by_contra! lt
    have eq := Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp
      (le_bot_iff.mp (show Order.coheight y ≤ 0 from Order.le_of_lt_succ lt)))
    subst y
    rw [r.genericPoint_eq_of_isDominant] at hy
    have z := x.property
    rw [← hy, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at z
    norm_num at z
  have out := ord.outside zero ⟨y, cod⟩
  change y ∉ (r.conductor.comap r).support at out
  rw [support_comap] at out
  rw [← hy]
  exact out

end Detection

theorem normal_surface_cm [IsNormalScheme X] [IsNoetherian X]
    (dim : topologicalKrullDim X = 2) : X.IsCohenMacaulay := by
  constructor
  intro x
  have : Ring.KrullDimLE 2 (X.presheaf.stalk x) := by
    apply Ring.krullDimLE_iff.mpr
    rw [ringKrullDim_stalk_eq_coheight]
    simpa [dim] using TauCeti.coheight_le_topologicalKrullDim x
  exact Module.isCohenMacaulay_self_of_isIntegrallyClosed_of_krullDimLE_two

end Surfaces.Geonormal
