/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.DivisorialBranch
public import Mathlib.RingTheory.Valuation.LocalSubring
import Surfaces.Red.Models.Contractions.Modification
import Mathlib.FieldTheory.FinTrdeg
import all Surfaces.Geonormal.SingularBranch
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! # Valuations dominating infinite singular branches -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Geonormal.Taylor

universe u
variable {K F : Type u} [Field K] [Field F]

/-- Passing to open neighborhoods preserves the isomorphism type of the stalk. -/
def Realizes (A : LocalSubring F) : PointGerm.{u} → Prop :=
  Quot.lift (fun a ↦ Nonempty (a.1.presheaf.stalk a.2 ≃+* A.toSubring)) (by
    intro a b e
    cases e with
    | ofOpen i y =>
      let t := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv
      exact propext ⟨fun ⟨h⟩ ↦ ⟨t.trans h⟩, fun ⟨h⟩ ↦ ⟨t.symm.trans h⟩⟩)

private noncomputable def rangeEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    (f : R →+* F) (hf : Function.Injective f) : R ≃+* (LocalSubring.range f).toSubring :=
  RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ e ↦ hf (congrArg Subtype.val e), f.rangeRestrict_surjective⟩

/-- Extend an embedding of the old stalk along the birational map. -/
private theorem extend_embedding {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (π : Z ⟶ X) [IsModification π] (z : Z) (i : X.presheaf.stalk (π z) →+* F)
    (hi : Function.Injective i) :
    ∃ j : Z.presheaf.stalk z →+* F, Function.Injective j ∧
      ∀ a, j ((π.stalkMap z).hom a) = i a := by
  have : IsIso π.functionFieldMap :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Surfaces.Red.Modification.bijective π)
  let e := (asIso π.functionFieldMap).commRingCatIsoToRingEquiv
  let l : X.functionField →+* F := IsFractionRing.lift hi
  let j := (l.comp e.symm.toRingHom).comp (algebraMap (Z.presheaf.stalk z) Z.functionField)
  refine ⟨j, (l.injective.comp e.symm.injective).comp (IsFractionRing.injective _ _), ?_⟩
  intro a
  change l (e.symm (algebraMap _ Z.functionField (π.stalkMap z a))) = i a
  rw [← π.functionFieldMap_algebraMap_stalk]
  exact (congrArg l (e.symm_apply_apply _)).trans (IsFractionRing.lift_algebraMap hi a)

/-- A valuation above the new ring sees the two prescribed images inside its own ring. -/
def imageIn (V A : LocalSubring F) : Set V.toSubring := {x | x.val ∈ A.toSubring}

/-- Each stalk can be embedded in the same field as its predecessor, preserving
domination and the transition after passage to any common local overring. -/
theorem SingularStep.extend {x y : PointGerm.{u}} (step : SingularStep K y x)
    (A : LocalSubring F) (ha : Realizes A x) :
    ∃ T : LocalSubring F, Realizes T y ∧ A < T ∧
      ∀ V : LocalSubring F, T ≤ V →
        BranchStepOver K V.toSubring y x (imageIn V A) (imageIn V T) := by
  cases step with
  | @above X int norm f ft qc dim x hx Z iz nz q fin modif z hz over loc =>
    let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
    have := isNoetherian_of_finiteType f
    let _ : X.Over (Spec (.of K)) := ⟨f⟩
    have : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
    have := Surfaces.Eff.PointBlowup.modification x (hx.isClosed f dim)
      (surface_stalk_dim K dim (hx.isClosed f dim))
    have : IsModification π := inferInstance
    have h : Realizes A (pointGerm (π z)) := by rw [show π z = x from over]; exact ha
    obtain ⟨e⟩ := (show Nonempty (X.presheaf.stalk (π z) ≃+* A.toSubring) from h)
    let i := A.toSubring.subtype.comp e.toRingHom
    obtain ⟨j, hj, eq⟩ := extend_embedding π z i (A.toSubring.subtype_injective.comp e.injective)
    let T := LocalSubring.range j
    let d := rangeEquiv j hj
    have mem (a : A.toSubring) : j ((π.stalkMap z).hom (e.symm a)) = a.val := by
      rw [eq]
      exact congrArg Subtype.val (e.apply_symm_apply a)
    have sub : A.toSubring ≤ T.toSubring := fun a h ↦ ⟨_, mem ⟨a, h⟩⟩
    have : IsLocalHom d.toRingHom := IsLocalHom.of_surjective _ d.surjective
    have : IsLocalHom e.symm.toRingHom := IsLocalHom.of_surjective _ e.symm.surjective
    have le : A ≤ T := by
      refine ⟨sub, ?_⟩
      have he : Subring.inclusion sub =
          d.toRingHom.comp ((π.stalkMap z).hom.comp e.symm.toRingHom) :=
        RingHom.ext fun a ↦ Subtype.ext (mem a).symm
      rw [he]
      infer_instance
    refine ⟨T, ⟨d⟩, lt_of_le_of_ne le ?_, ?_⟩
    · intro same
      apply loc.2.1
      intro b
      have hb : j b ∈ A.toSubring := by rw [same]; exact ⟨b, rfl⟩
      exact ⟨_, hj (mem ⟨j b, hb⟩)⟩
    · intro V hv
      let g := (Subring.inclusion hv.1).comp d.toRingHom
      have := hv.2
      have : IsLocalHom g := by unfold g; infer_instance
      have left : imageIn V A = Set.range (g.comp (π.stalkMap z).hom) := by
        ext a
        constructor
        · intro h
          exact ⟨_, Subtype.ext (mem ⟨a.val, h⟩)⟩
        · rintro ⟨b, rfl⟩
          change j ((π.stalkMap z).hom b) ∈ A.toSubring
          rw [eq]
          exact (e b).property
      have right : imageIn V T = Set.range g := by
        ext a
        exact ⟨fun ⟨b, h⟩ ↦ ⟨b, Subtype.ext h⟩, fun ⟨b, h⟩ ↦ ⟨b, congrArg Subtype.val h⟩⟩
      rw [left, right]
      exact .above f dim x hx q z hz over g

/-- A valuation dominating the directed union dominates every ring in the sequence. -/
theorem valuation_above_sequence (A : ℕ → LocalSubring F) (h : Monotone A) :
    ∃ V : ValuationSubring F, ∀ n, A n ≤ V.toLocalSubring := by
  let R := ⨆ n, (A n).toSubring
  have inc (n : ℕ) : (A n).toSubring ≤ R := le_iSup (fun i ↦ (A i).toSubring) n
  have dir := (LocalSubring.toSubring_mono.comp h).directed_le
  have localR : IsLocalRing R := by
    constructor
    rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    obtain ⟨i, hi⟩ := (Subring.mem_iSup_of_directed dir).mp ha
    obtain ⟨j, hj⟩ := (Subring.mem_iSup_of_directed dir).mp hb
    obtain ⟨k, ik, jk⟩ := dir i j
    exact ((A k).isLocalRing.isUnit_or_isUnit_of_add_one
      (a := ⟨a, ik hi⟩) (b := ⟨b, jk hj⟩) (Subtype.ext congr(($e).val))).imp
      (fun u ↦ u.map (Subring.inclusion (inc k))) (fun u ↦ u.map (Subring.inclusion (inc k)))
  obtain ⟨V, hv⟩ := (@LocalSubring.mk _ _ R localR).exists_le_valuationSubring
  refine ⟨V, fun i ↦ le_trans ⟨inc i, ⟨?_⟩⟩ hv⟩
  rintro ⟨a, ha⟩ unit
  obtain ⟨⟨b, hb⟩, e⟩ := isUnit_iff_exists_inv.mp unit
  obtain ⟨j, hj⟩ := (Subring.mem_iSup_of_directed dir).mp hb
  apply (h (le_max_left i j)).2.map_nonunit
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨b, (h (le_max_right i j)).1 hj⟩, Subtype.ext congr(($e).val)⟩

/-- Starting with any realization, embed the entire branch in its field and
keep the two stalk images compatible in every dominating valuation ring. -/
theorem valuation_of_branch (g : ℕ → PointGerm.{u})
    (steps : ∀ n, SingularStep K (g (n + 1)) (g n))
    (A : LocalSubring F) (ha : Realizes A (g 0)) :
    ∃ (R : ℕ → LocalSubring F) (V : ValuationSubring F),
      R 0 = A ∧ StrictMono R ∧ (∀ n, Realizes (R n) (g n)) ∧
      (∀ n, R n ≤ V.toLocalSubring) ∧
      ∀ n, BranchStepOver K V.toLocalSubring.toSubring (g (n + 1)) (g n)
        (imageIn V.toLocalSubring (R n)) (imageIn V.toLocalSubring (R (n + 1))) := by
  let D (n : ℕ) := {T : LocalSubring F // Realizes T (g n)}
  have nextRing (n : ℕ) (T : D n) :
      ∃ U : D (n + 1), T.val < U.val ∧ ∀ W : LocalSubring F, U.val ≤ W →
        BranchStepOver K W.toSubring (g (n + 1)) (g n) (imageIn W T.val) (imageIn W U.val) := by
    obtain ⟨U, hu, lt, comp⟩ := (steps n).extend T.val T.property
    exact ⟨⟨U, hu⟩, lt, comp⟩
  choose nextR spec using nextRing
  let r : ∀ n, D n := Nat.rec (motive := D) ⟨A, ha⟩ nextR
  let R (n : ℕ) := (r n).val
  have mono : StrictMono R := strictMono_nat_of_lt_succ fun n ↦ (spec n (r n)).1
  obtain ⟨V, hv⟩ := valuation_above_sequence R mono.monotone
  exact ⟨R, V, rfl, mono, fun n ↦ (r n).property, hv, fun n ↦
    (spec n (r n)).2 V.toLocalSubring (hv (n + 1))⟩

/-- A branch inside one surface function field. The successive local rings are
ordered by domination, and the valuation sees the actual blowup transitions. -/
structure ValuedBranch (K : Type u) [Field K] (X : Scheme.{u}) [IsIntegral X]
    (g : ℕ → PointGerm.{u}) where
  center : X
  start : pointGerm center = g 0
  rings : ℕ → LocalSubring X.functionField
  initial : rings 0 = LocalSubring.range (algebraMap (X.presheaf.stalk center) X.functionField)
  strict : StrictMono rings
  stalks : ∀ n, Realizes (rings n) (g n)
  V : ValuationSubring X.functionField
  dominates : ∀ n, rings n ≤ V.toLocalSubring
  steps : ∀ n, BranchStepOver K V (g (n + 1)) (g n)
    (imageIn V.toLocalSubring (rings n)) (imageIn V.toLocalSubring (rings (n + 1)))

variable {X : Scheme.{u}} [IsIntegral X] {g : ℕ → PointGerm.{u}}

/-- Use the function field of any integral representative of the starting germ. -/
theorem valuedBranch_of_start (steps : ∀ n, SingularStep K (g (n + 1)) (g n))
    (x : X) (start : pointGerm x = g 0) : Nonempty (ValuedBranch K X g) := by
  let i := algebraMap (X.presheaf.stalk x) X.functionField
  have h : Realizes (LocalSubring.range i) (g 0) := by
    rw [← start]
    exact ⟨rangeEquiv i (IsFractionRing.injective _ _)⟩
  obtain ⟨R, V, eq, mono, stalks, dom, comp⟩ := valuation_of_branch g steps _ h
  exact ⟨⟨x, start, R, eq, mono, stalks, V, dom, comp⟩⟩

namespace ValuedBranch

variable (b : ValuedBranch K X g)

/-- The valuation contains the initial stalk in its canonical embedding. -/
theorem contains (a : X.presheaf.stalk b.center) :
    algebraMap (X.presheaf.stalk b.center) X.functionField a ∈ b.V := by
  apply (b.dominates 0).1
  rw [b.initial]
  exact ⟨a, rfl⟩

variable [X.Over (Spec (.of K))]

/-- The ground field embeds as constants in the dominating valuation ring. -/
noncomputable def constants : K →+* b.V :=
  (algebraMap K X.functionField).codRestrict b.V fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (X.presheaf.stalk b.center) X.functionField]
    exact b.contains _

/-- The valuation from an infinite branch cannot be essentially of finite type
over the ground field, even without assuming discreteness. -/
theorem not_essFiniteType [IsAlgClosed K] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {p : ℕ} [CharP K p] (hp : 0 < p) (dim : topologicalKrullDim X = 2) :
    let _ := b.constants.toAlgebra
    ¬ Algebra.EssFiniteType K b.V := by
  intro alg ft
  have : IsScalarTower K b.V X.functionField := .of_algebraMap_eq (fun _ ↦ rfl)
  have td : Algebra.trdeg K X.functionField = 2 := by
    rw [topologicalKrullDim_eq_toNat_trdeg_functionField K] at dim
    rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 K X.functionField)]
    exact_mod_cast dim
  let A (n : ℕ) : Set b.V := imageIn b.V.toLocalSubring (b.rings n)
  have frac : ∀ z : X.functionField, ∃ a ∈ A 0, ∃ d ∈ A 0,
      algebraMap b.V X.functionField a / algebraMap b.V X.functionField d = z := by
    intro z
    obtain ⟨a, d, _, eq⟩ := IsFractionRing.div_surjective (X.presheaf.stalk b.center) z
    have mem (t : X.presheaf.stalk b.center) : (⟨_, b.contains t⟩ : b.V) ∈ A 0 := by
      unfold A
      rw [b.initial]
      exact ⟨t, rfl⟩
    exact ⟨_, mem a, _, mem d, eq⟩
  obtain ⟨N, bound⟩ := local_model_branch_bound K X.functionField hp td (A 0) frac
  exact (lt_irrefl N) (bound g A N rfl fun i _ ↦ b.steps i)

end ValuedBranch

/-- A remaining obstruction to termination, expressed in a single surface
function field with a valuation ring outside the essentially finite type case. -/
def HasNonDivisorialBranch (K : Type u) [Field K] : Prop :=
  ∃ (X : Scheme.{u}) (_ : IsIntegral X) (_ : IsNormalScheme X)
    (_ : X.Over (Spec (.of K))) (_ : LocallyOfFiniteType (X ↘ Spec (.of K)))
    (_ : QuasiCompact (X ↘ Spec (.of K))) (_ : topologicalKrullDim X = 2)
    (g : ℕ → PointGerm.{u}) (b : ValuedBranch K X g),
    let _ := b.constants.toAlgebra
    ¬ Algebra.EssFiniteType K b.V

/-- In positive characteristic it suffices to exclude branches dominated by
valuation rings that are not essentially of finite type. -/
theorem noInfiniteBranch_iff_noNonDivisorialBranch [IsAlgClosed K] {p : ℕ} [CharP K p]
    (hp : 0 < p) : NoInfiniteSingularBranch K ↔ ¬ HasNonDivisorialBranch K := by
  constructor
  · rintro empty ⟨X, int, norm, base, ft, qc, dim, g, b, _⟩
    exact empty.false ⟨g, fun n ↦ (b.steps n).step⟩
  · intro none
    constructor
    rintro ⟨g, steps⟩
    have first := steps 0
    generalize eq : g 0 = x at first
    generalize g (0 + 1) = y at first
    cases first with
    | @above X int norm f ft qc dim x hx Z iz nz q fin modif z hz over loc =>
      let _ : X.Over (Spec (.of K)) := ⟨f⟩
      have ft' : LocallyOfFiniteType (X ↘ Spec (.of K)) := ft
      have qc' : QuasiCompact (X ↘ Spec (.of K)) := qc
      obtain ⟨b⟩ := valuedBranch_of_start steps x eq.symm
      exact none ⟨X, int, norm, inferInstance, ft', qc', dim, g, b,
        b.not_essFiniteType hp dim⟩

/-- The remaining valuation case suffices for the resolution input to Theorem 8.3. -/
theorem isolatedResolution_of_noNonDivisorialBranch [IsAlgClosed K] {p : ℕ} [CharP K p]
    (hp : 0 < p) (h : ¬ HasNonDivisorialBranch K) : IsolatedResolutionExists K :=
  isolatedResolution_of_noInfiniteBranch ((noInfiniteBranch_iff_noNonDivisorialBranch hp).mpr h)

end Surfaces.Geonormal.Taylor
