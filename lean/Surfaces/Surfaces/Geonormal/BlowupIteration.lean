/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.NormalizedBlowup
public import Mathlib.Data.Multiset.DershowitzManna
import all Surfaces.Geonormal.GeometricChains

/-! # Iteration by descent on the multiset of singularity ranks -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Geonormal.Taylor

universe u v
variable {α : Type v} [Preorder α]

/-- Replacing one point by any finite family of strictly smaller points decreases
the multiset of ranks. Points away from the center need only inject into the old set. -/
theorem rank_multiset_lt {B C : Type u} (S : Finset B) (T : Finset C)
    (p : C → B) (x : B) (hx : x ∈ S) (r : B → α) (s : C → α)
    (maps : ∀ z ∈ T, p z ∈ S) (inj : Set.InjOn p {z | p z ≠ x})
    (same : ∀ z ∈ T, p z ≠ x → s z = r (p z))
    (drop : ∀ z ∈ T, p z = x → s z < r x) :
    Multiset.IsDershowitzMannaLT (T.val.map s) (S.val.map r) := by
  classical
  let A := T.filter fun z ↦ p z ≠ x
  let I := A.image p
  have sub : I ⊆ S := by
    intro b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    exact maps z (Finset.mem_filter.mp hz).1
  have miss : x ∉ I := by
    intro h
    obtain ⟨z, hz, e⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hz).2 e
  have eq : A.val.map s = I.val.map r := by
    unfold I
    rw [Finset.image_val_of_injOn (s := A) (inj.mono (fun z hz ↦ (Finset.mem_filter.mp hz).2)),
      Multiset.map_map]
    exact Multiset.map_congr rfl fun z hz ↦
      same z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  let Y := T.val.filter fun z ↦ ¬ p z ≠ x
  let Z := S.val.filter fun b ↦ b ∉ I
  have mem : r x ∈ Z.map r := Multiset.mem_map.mpr
    ⟨x, Multiset.mem_filter.mpr ⟨hx, miss⟩, rfl⟩
  refine ⟨I.val.map r, Y.map s, Z.map r, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ by simp [h] at mem
  · rw [← eq, ← Multiset.map_add]
    exact congrArg (Multiset.map s) (Multiset.filter_add_not (fun z ↦ p z ≠ x) T.val).symm
  · have e : I = S.filter (· ∈ I) := by
      ext b
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨sub h, h⟩, And.right⟩
    rw [← Multiset.map_add]
    have h : I.val + Z = S.val := by
      conv => lhs; arg 1; rw [e]
      exact Multiset.filter_add_not (· ∈ I) S.val
    rw [h]
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨ht, he⟩ := Multiset.mem_filter.mp hz
    exact ⟨r x, mem, drop z ht (not_not.mp he)⟩

variable {K : Type u} [Field K] {X Z : Scheme.{u}}

/-- A rank invariant under restriction to opens, strictly decreasing at singular
points over the center of a normalized point blowup. -/
structure SingularityRank (K : Type u) [Field K] (α : Type v) [Preorder α] where
  value : ∀ X : Scheme.{u}, X → α
  invariant : ∀ {Y X : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i] (y : Y),
    value Y y = value X (i y)
  decreases : ∀ {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f],
    topologicalKrullDim X = 2 → ∀ x : X, Singular x →
    ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
      (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup) [IsFinite q] [IsModification q]
      (z : Z), Singular z → (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) z = x →
      value Z z < value X x

/-- A finite sequence of normalized blowups at singular points, in order from the base. -/
inductive NormalizedTower : {W X : Scheme.{u}} → (W ⟶ X) → Prop
  | id (X : Scheme.{u}) : NormalizedTower (𝟙 X)
  | step {W Z X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
      [IsIntegral Z] [IsNormalScheme Z] (x : X) (sing : Singular x)
      (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup) [IsFinite q] [IsModification q]
      [IsModification (q ≫ (X.fromSpecResidueField x).ker.blowupToBase)]
      {g : W ⟶ Z} (rest : NormalizedTower g) :
      NormalizedTower (g ≫ q ≫ (X.fromSpecResidueField x).ker.blowupToBase)

theorem NormalizedTower.modification {g : Z ⟶ X} (t : NormalizedTower g) :
    IsModification g := by
  induction t with
  | id => infer_instance
  | step _ _ _ _ ih => infer_instance

/-- Away from the center, singular points inject into the old surface with unchanged rank. -/
theorem SingularityRank.away (r : SingularityRank K α) [IsIntegral X] [IsNormalScheme X]
    [IsIntegral Z] (x : X) (cl : IsClosed {x})
    (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup) [IsFinite q]
    [IsModification (q ≫ (X.fromSpecResidueField x).ker.blowupToBase)] :
    let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
    Set.InjOn π {z | π z ≠ x} ∧ ∀ z, π z ≠ x → r.value Z z = r.value X (π z) := by
  intro π
  let U : X.Opens := ⟨{x}ᶜ, cl.isOpen_compl⟩
  have openMap (z : Z) (hz : π z ≠ x) : IsOpenImmersion ((π ⁻¹ᵁ U).ι ≫ π) := by
    have : Nonempty U := ⟨⟨π z, hz⟩⟩
    have : IsIso (π ∣_ U) := finite_over_blowup_iso x cl q U (fun h ↦ h rfl)
    rw [← morphismRestrict_ι]
    infer_instance
  constructor
  · intro z hz w hw eq
    have := openMap z hz
    exact congrArg Subtype.val
      (((π ⁻¹ᵁ U).ι ≫ π).isOpenEmbedding.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) eq)
  · intro z hz
    have := openMap z hz
    exact (r.invariant (π ⁻¹ᵁ U).ι ⟨z, hz⟩).symm.trans
      (r.invariant ((π ⁻¹ᵁ U).ι ≫ π) ⟨z, hz⟩)

section
variable [PerfectField K] [WellFoundedLT α]

/-- Local rank descent terminates even when a singular point splits into several. -/
theorem SingularityRank.resolve (r : SingularityRank K α) [IsIntegral X] [IsNormalScheme X]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f]
    (dim : topologicalKrullDim X = 2) :
    ∃ (W : Scheme.{u}) (_ : IsIntegral W) (_ : IsRegular W) (π : W ⟶ X),
      NormalizedTower π := by
  classical
  let S := (singular_finite f dim).toFinset
  have spec : ∀ x, x ∈ S ↔ Singular x := fun x ↦ Set.Finite.mem_toFinset _
  clear_value S
  generalize he : S.val.map (r.value X) = m
  have wf : WellFounded (Multiset.IsDershowitzMannaLT (α := α)) :=
    Multiset.wellFounded_isDershowitzMannaLT
  induction m using wf.induction generalizing X with
  | h m ih =>
    by_cases h : ∃ x : X, Singular x
    · obtain ⟨x, hx⟩ := h
      have cl := hx.isClosed f dim
      obtain ⟨Z, int, norm, q, fin, modif, comp, dz⟩ := normalized_point_blowup f dim x cl
      let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
      let T := (singular_finite (π ≫ f) dz).toFinset
      have ts : ∀ z, z ∈ T ↔ Singular z := fun z ↦ Set.Finite.mem_toFinset _
      obtain ⟨inj, same⟩ := r.away x cl q
      have lt : Multiset.IsDershowitzMannaLT (T.val.map (r.value Z)) m := by
        rw [← he]
        refine rank_multiset_lt S T π x ((spec x).mpr hx) _ _ ?_ inj
          (fun z _ ↦ same z) (fun z hz ↦ r.decreases f dim x hx q z ((ts z).mp hz))
        intro z hz
        apply (spec _).mpr
        rcases singular_image_of_blowup x cl q z ((ts z).mp hz) with e | e
        · rw [show π z = x from e]
          exact hx
        · exact e
      obtain ⟨W, iw, reg, g, tower⟩ := ih _ lt (π ≫ f) dz T ts rfl
      exact ⟨W, iw, reg, g ≫ π, .step x hx q tower⟩
    · have noeth := isNoetherian_of_finiteType f
      have reg : IsRegular X := ⟨fun x ↦ Classical.byContradiction fun hx ↦ h ⟨x, hx⟩⟩
      exact ⟨X, inferInstance, reg, 𝟙 X, .id X⟩

/-- The descent criterion supplies the affine resolution input of Theorem 8.3. -/
theorem SingularityRank.isolated (r : SingularityRank K α) : IsolatedResolutionExists K := by
  intro Y int norm aff g ft dim _ _
  obtain ⟨W, iw, reg, π, tower⟩ := r.resolve g dim
  exact ⟨W, iw, reg, π, tower.modification⟩

end

variable [WellFoundedLT α] [IsAlgClosed K] [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] [IsIntegral X] [IsNormalScheme X] {x : X}

/-- The genus dichotomy from local rank descent and the minimal presentation. -/
theorem local_geometric_genus_of_rank (r : SingularityRank K α)
    {p : ℕ} [CharP K p] (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (sing : Singular x)
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ IsLocalRing.maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2)) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ localGeometricGenus K
      (ReferenceResolution.exists_of_isolated K r.isolated dim sing) :=
  local_geometric_genus_of_isolated K r.isolated large dim sing D ht hit ci

end Surfaces.Geonormal.Taylor
