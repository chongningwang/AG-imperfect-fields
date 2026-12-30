/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BlowupIteration
public import Mathlib.SetTheory.Ordinal.Rank
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-! # Singular branches of normalized point blowups -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Geonormal.Taylor

universe u v
variable {K : Type u} [Field K] {X Z : Scheme.{u}}

/-- At a point above the blowup center its maximal ideal extends to a principal ideal.
This persists after any further morphism, including normalization. -/
theorem center_extension_principal (x : X) (cl : IsClosed {x})
    (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup) (z : Z)
    (over : (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) z = x) :
    let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
    ((maximalIdeal (X.presheaf.stalk (π z))).map (π.stalkMap z).hom).IsPrincipal := by
  intro π
  let I := (X.fromSpecResidueField x).ker
  have eq : maximalIdeal (X.presheaf.stalk (π z)) = I.stalkIdeal (π z) := by
    rw [show π z = x from over]
    exact (Surfaces.Eff.PointBlowup.center_stalk x cl).symm
  rw [eq, ← stalkIdeal_comap]
  unfold π
  rw [comap_comp, stalkIdeal_comap]
  obtain ⟨U, hz, a, ha⟩ := I.isEffectiveCartier_comap_blowupToBase.locallyPrincipal (q z)
  rw [stalkIdeal_eq_map _ U _ hz, ha, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton]
  exact ⟨_, rfl⟩

/-- The exceptional ideal is strictly smaller than the new maximal ideal. -/
theorem center_extension_lt [IsLocallyNoetherian Z] (x : X) (cl : IsClosed {x})
    (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup) (z : Z)
    (over : (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) z = x)
    (dim : ringKrullDim (Z.presheaf.stalk z) = 2) :
    let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
    (maximalIdeal (X.presheaf.stalk (π z))).map (π.stalkMap z).hom <
      maximalIdeal (Z.presheaf.stalk z) := by
  intro π
  refine lt_of_le_of_ne (map_maximalIdeal_le _) fun e ↦ ?_
  apply not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (R := Z.presheaf.stalk z)
    (by rw [dim]; decide)
  rw [← e]
  exact center_extension_principal x cl q z over

/-- Identify pointed schemes under passage to an open neighborhood. -/
inductive OpenRestriction : (Σ X : Scheme.{u}, X) → (Σ X : Scheme.{u}, X) → Prop
  | ofOpen {Y X : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i] (y : Y) :
      OpenRestriction ⟨Y, y⟩ ⟨X, i y⟩

abbrev PointGerm := Quot OpenRestriction.{u}

def pointGerm {X : Scheme.{u}} (x : X) : PointGerm.{u} := Quot.mk _ ⟨X, x⟩

/-- Follow just one singular point above the previous center. Include the local
algebra of the transition so it is available when analyzing a branch. -/
inductive SingularStep (K : Type u) [Field K] : PointGerm.{u} → PointGerm.{u} → Prop
  | above {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
      (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f]
      (dim : topologicalKrullDim X = 2) (x : X) (hx : Singular x)
      {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
      (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup) [IsFinite q] [IsModification q]
      (z : Z) (hz : Singular z)
      (over : (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) z = x)
      (localMap : let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
                  let φ := (π.stalkMap z).hom
                  let J := (maximalIdeal (X.presheaf.stalk (π z))).map φ
                  Function.Injective φ ∧ ¬ Function.Surjective φ ∧ J.IsPrincipal ∧
                    J < maximalIdeal (Z.presheaf.stalk z)) :
      SingularStep K (pointGerm z) (pointGerm x)

/-- Every singular successor gives a strict local extension, with no rank assumption. -/
theorem singularStep_of_blowup [IsIntegral X] [IsNormalScheme X]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f]
    (dim : topologicalKrullDim X = 2) (x : X) (hx : Singular x)
    [IsIntegral Z] [IsNormalScheme Z]
    (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup) [IsFinite q] [IsModification q]
    (z : Z) (hz : Singular z)
    (over : (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) z = x) :
    SingularStep K (pointGerm z) (pointGerm x) := by
  refine .above f dim x hx q z hz over ?_
  let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
  have cl := hx.isClosed f dim
  have := isNoetherian_of_finiteType f
  let _ : X.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  have := Surfaces.Eff.PointBlowup.modification x cl (surface_stalk_dim K dim cl)
  have : IsModification π := inferInstance
  have dz := ((IsModification.birational π).topologicalKrullDim_eq_of_locallyOfFiniteType
    (π ≫ f) f).trans dim
  have := isNoetherian_of_finiteType (π ≫ f)
  let _ : Z.Over (Spec (.of K)) := ⟨π ≫ f⟩
  have : LocallyOfFiniteType (Z ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType (π ≫ f))
  have lt := center_extension_lt x cl q z over
    (surface_stalk_dim K dz (hz.isClosed (π ≫ f) dz))
  exact ⟨π.stalkMap_injective_of_isDominant z,
    fun sur ↦ lt.ne (map_maximalIdeal_of_surjective _ sur),
    center_extension_principal x cl q z over, lt⟩

/-- No infinite sequence of singular successors, allowing changes of open neighborhoods. -/
def NoInfiniteSingularBranch (K : Type u) [Field K] : Prop :=
  IsEmpty {b : ℕ → PointGerm.{u} // ∀ n, SingularStep K (b (n + 1)) (b n)}

/-- The ordinal height of the tree of singular successors is intrinsic to the germ. -/
noncomputable def branchRank (h : NoInfiniteSingularBranch K) :
    SingularityRank K Ordinal.{u + 1} := by
  letI wf : WellFounded (SingularStep K) := wellFounded_iff_isEmpty_descending_chain.mpr h
  refine ⟨fun _ x ↦ WellFounded.rank (SingularStep K) (pointGerm x), ?_, ?_⟩
  · intro Y X i oi y
    exact congrArg (WellFounded.rank (SingularStep K)) (Quot.sound (.ofOpen i y))
  · intro X int norm f ft qc dim x hx Z iz nz q fin modif z hz over
    exact WellFounded.rank_lt_of_rel (singularStep_of_blowup f dim x hx q z hz over)

/-- Conversely any well-founded rank rules out every infinite singular branch. -/
theorem SingularityRank.noInfiniteBranch {α : Type v} [Preorder α] [WellFoundedLT α]
    (r : SingularityRank K α) : NoInfiniteSingularBranch K := by
  let v : PointGerm.{u} → α := Quot.lift (fun a ↦ r.value a.1 a.2) (by
    intro a b e
    cases e with
    | ofOpen i y => exact r.invariant i y)
  apply wellFounded_iff_isEmpty_descending_chain.mp
  apply (InvImage.wf v wellFounded_lt).mono
  intro a b step
  cases step with
  | above f dim x hx q z hz over _ => exact r.decreases f dim x hx q z hz over

theorem noInfiniteBranch_iff_rank :
    NoInfiniteSingularBranch K ↔ Nonempty (SingularityRank K Ordinal.{u + 1}) :=
  ⟨fun h ↦ ⟨branchRank h⟩, fun ⟨r⟩ ↦ r.noInfiniteBranch⟩

/-- Excluding a single infinite path suffices even when the blowups branch. -/
theorem isolatedResolution_of_noInfiniteBranch [PerfectField K]
    (h : NoInfiniteSingularBranch K) : IsolatedResolutionExists K :=
  (branchRank h).isolated

variable [IsAlgClosed K] [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] [IsIntegral X] [IsNormalScheme X] {x : X}

/-- The genus dichotomy under the local no-infinite-branch hypothesis. -/
theorem local_geometric_genus_of_noInfiniteBranch (h : NoInfiniteSingularBranch K)
    {p : ℕ} [CharP K p] (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (sing : Singular x)
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ IsLocalRing.maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2)) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ localGeometricGenus K
      (ReferenceResolution.exists_of_isolated K (branchRank h).isolated dim sing) :=
  local_geometric_genus_of_rank (branchRank h) large dim sing D ht hit ci

end Surfaces.Geonormal.Taylor
