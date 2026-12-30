/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.GeometricNormality
import Surfaces.Eff.Descent
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import Surfaces.Eff.CanonicalChange
public import Surfaces.Geonormal.Vanishing
import Surfaces.Eff.CanonicalUnique
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import all Surfaces.Geonormal.NormalityDescent
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! # Theorem 7.6 and the finite Frobenius reduction -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u

section Fields
variable {F L : Type u} [Field F] [Field L] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- A finite set which generates a field over its p-th powers suffices
for finiteness of Frobenius. -/
theorem finite_frobenius_of_generators (s : Set F) (fin : s.Finite)
    (gen : ∀ M : Subfield F, s ⊆ M → (∀ x : F, x ^ p ∈ M) → ∀ x : F, x ∈ M) :
    (frobenius F p).Finite := by
  let _ : Algebra F F := (frobenius F p).toAlgebra
  let M := IntermediateField.adjoin F s
  have eq : M = ⊤ := eq_top_iff.mpr fun x _ ↦ gen M.toSubfield
    (IntermediateField.subset_adjoin F s) (fun y ↦ M.algebraMap_mem y) x
  have fg : M.FG := IntermediateField.fg_adjoin_of_finite fin
  rw [eq] at fg
  have : Algebra.EssFiniteType F F := IntermediateField.fg_top_iff.mp fg
  have : IsPurelyInseparable F F := (isPurelyInseparable_iff_pow_mem F p).mpr
    fun x ↦ ⟨1, x, by rw [pow_one]; rfl⟩
  have := IsPurelyInseparable.isAlgebraic F F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic (F := F) (E := F)

/-- A finitely generated field has finite Frobenius. -/
theorem finite_frobenius_of_fg (F : Type u) [Field F] [CharP F p] [Field.FG F] :
    (frobenius F p).Finite := by
  obtain ⟨s, hs⟩ := Field.FG.finitely_generated (L := F)
  apply finite_frobenius_of_generators (s : Set F) s.finite_toSet
  intro M h _ x
  exact (Subfield.closure_le.mpr h) (show x ∈ Subfield.closure (s : Set F) by rw [hs]; trivial)

variable [Algebra F L] [Algebra.IsSeparable F L] [CharP L p]

/-- A separable extension is generated over its p-th powers by the base field. -/
theorem separable_power_generation (M : Subfield L) (base : ∀ a : F, algebraMap F L a ∈ M)
    (powers : ∀ x : L, x ^ p ∈ M) (x : L) : x ∈ M := by
  let E := M.toIntermediateField base
  have : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
  have : IsPurelyInseparable E L := (isPurelyInseparable_iff_pow_mem E p).mpr
    fun y ↦ ⟨1, ⟨y ^ p, powers y⟩, by rw [pow_one]; rfl⟩
  obtain ⟨a, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable E L x
  exact a.property

/-- F-finiteness ascends to separable algebraic extensions of any degree. -/
theorem finite_frobenius_of_separable (L : Type u) [Field L] [Algebra F L]
    [Algebra.IsSeparable F L] [CharP L p] (fin : (frobenius F p).Finite) :
    (frobenius L p).Finite := by
  let _ : Algebra F F := (frobenius F p).toAlgebra
  have : Algebra.FiniteType F F := fin.to_finiteType
  obtain ⟨s, hs⟩ := IntermediateField.fg_top (F := F) (E := F)
  apply finite_frobenius_of_generators (algebraMap F L '' (s : Set F))
    (s.finite_toSet.image _)
  intro M sub powers
  apply separable_power_generation (F := F) M _ powers
  let N := M.comap (algebraMap F L)
  have base (a : F) : algebraMap F F a ∈ N := by
    change algebraMap F L (a ^ p) ∈ M
    rw [map_pow]
    exact powers _
  let E := N.toIntermediateField base
  have le : IntermediateField.adjoin F (s : Set F) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx ↦ sub ⟨x, hx, rfl⟩)
  rw [hs] at le
  exact fun a ↦ le (show a ∈ (⊤ : IntermediateField F F) from trivial)

end Fields

variable {k F : Type u} [Field k] [Field F] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of F))] {ω : InvertibleSheaf X} {p : ℕ}

section Model
variable [Algebra F k] {j : X ⟶ Y}
  (sq : IsPullback j (X ↘ Spec (.of k)) (Y ↘ Spec (.of F)) (Spec.algebraMap F k))
include sq

/-- Exact constants descend because the square of global section rings
is a pushout and isomorphisms descend under faithfully flat base change. -/
theorem model_constants (h : RegularSurface k X) [IsProper (Y ↘ Spec (.of F))] :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections F Y) := by
  have : CompactSpace Y := compactSpace_of_universallyClosed (Y ↘ Spec (.of F))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of F))
  have push := isPushout_baseRingToStructurePresheaf_app_of_flat
    (R := F) (R' := k) sq (W := ⊤) isCompact_univ isQuasiSeparated_univ (W' := ⊤) rfl
  simp only [Scheme.baseRingToStructurePresheaf_app_top] at push
  have pull := isPullback_SpecMap_of_isPushout _ _ _ _ push
  have : IsIso (CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections k X)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h.constants
  have iso : IsIso (Spec.map (CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections F Y))) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms _)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) pull.flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ (by infer_instance)
  have : IsIso (Scheme.Spec.map (CommRingCat.ofHom
    (Scheme.Modules.baseRingToGlobalSections F Y)).op) := iso
  have := isIso_of_reflects_iso (CommRingCat.ofHom
    (Scheme.Modules.baseRingToGlobalSections F Y)).op Scheme.Spec
  have := isIso_of_op (CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections F Y))
  exact ConcreteCategory.bijective_of_isIso
    (CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections F Y))

/-- A proper model with an ample line inherits all the surface hypotheses. -/
theorem model_surface (h : RegularSurface k X) (proper : IsProper (Y ↘ Spec (.of F)))
    (amp : ∃ L : LineBundleClass Y, L.IsAmple) : RegularSurface F Y := by
  have := h.integral
  have := h.regularScheme
  have : Flat j := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective j := MorphismProperty.of_isPullback sq.flip inferInstance
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of F))
  have := TauCeti.AlgebraicGeometry.IsRegular.of_flat_of_surjective j
  have : IrreducibleSpace Y :=
    Function.Surjective.irreducibleSpace j.continuous j.surjective
  have int := isIntegral_of_irreducibleSpace_of_isReduced Y
  have dim : topologicalKrullDim Y = 2 := by
    rw [← topologicalKrullDim_pullback_Spec_map_of_field (L := k) (Y ↘ Spec (.of F)),
      ← IsHomeomorph.topologicalKrullDim_eq _ sq.isoPullback.hom.homeomorph.isHomeomorph]
    exact h.dimension
  exact ⟨int, dim, fun _ ↦ inferInstance, proper, amp, model_constants sq h⟩

end Model

/-- A bare field of definition for the projective scheme. -/
def ProjectiveModel (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : CharP F p) (_ : Field.FG F) (_ : Algebra F k)
    (Y : Scheme.{u}) (_ : Y.Over (Spec (.of F))) (j : X ⟶ Y),
    IsPullback j (X ↘ Spec (.of k)) (Y ↘ Spec (.of F)) (Spec.algebraMap F k) ∧
    IsProper (Y ↘ Spec (.of F)) ∧ ∃ L : LineBundleClass Y, L.IsAmple

theorem ProjectiveModel.small [Fact p.Prime] (model : ProjectiveModel k X p)
    (h : RegularSurface k X)
    (can : IsCanonical k X ω) (triv : mk ω = 1) : SmallModel k X p := by
  obtain ⟨F, field, char, fg, alg, Y, over, j, sq, proper, amp⟩ := model
  have reg := model_surface sq h proper amp
  obtain ⟨L, c⟩ := CanonicalExistence.canonicalExists F reg
  have := reg.integral
  have := h.integral
  have := h.proper
  have eq : mk L = 1 := by
    apply field_injective sq
    rw [pullback_one, pullback_mk]
    exact (canonical_unique (TraceExtension.canonical sq reg c) can).trans triv
  refine ⟨F, field, char, alg, Y, over, j, L,
    finite_frobenius_of_separable _ (finite_frobenius_of_fg F), sq, reg, c, ?_⟩
  rw [eq]
  exact numTrivial_one

/-- The two geometric branches are needed only for trivial canonical class
over an F-finite separably closed field. -/
structure ReducedCases (p : ℕ) [Fact p.Prime] : Prop where
  resolve : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], (frobenius F p).Finite →
    SurfaceResolution (AlgebraicClosure F)
  plane : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], (frobenius F p).Finite →
    PointSequence.PlaneSquare (AlgebraicClosure F)
  cases : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], (frobenius F p).Finite →
    ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of F))] (h : RegularSurface F Y)
      (L : InvertibleSheaf Y), IsCanonical F Y L → mk L = 1 → BranchInputs h L p

theorem ReducedCases.small [Fact p.Prime] (I : ReducedCases.{u} p) (large : 13 ≤ p) :
    NormalOverSmallFields.{u} p := by
  intro F field char sep finite Y over h L can num
  by_contra bad
  have triv := line_trivial_ge_seven (by omega : 7 ≤ p) h can num bad num
  exact bad (normalOfCases large (I.resolve F finite) (I.plane F finite) h can num
    ((I.cases F finite Y h L can triv).toCaseInputs large finite (I.resolve F finite)))

variable [CharP k p]

/-- Over an F-finite field the given surface itself serves as the model. -/
theorem theorem_7_6_of_finite [Fact p.Prime] (large : 13 ≤ p) (finite : (frobenius k p).Finite)
    (I : ReducedCases.{u} p) (h : RegularSurface k X) (can : IsCanonical k X ω)
    (deg : TestDegrees k X ω (· = 0)) : GeomNormal k X := by
  apply normalOfSmallModel _ (I.small large)
  refine ⟨k, inferInstance, inferInstance, inferInstance, X, inferInstance, 𝟙 X, ω,
    finite_frobenius_of_separable _ finite, ?_, h, can, (numTrivial_mk ω).mpr deg⟩
  have e : Spec.algebraMap k k = 𝟙 _ := Spec.map_id _
  rw [e]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The field of definition is needed only for this particular surface,
and only when the ground field has infinite Frobenius degree. -/
structure Theorem76Inputs (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [Fact p.Prime] [CharP k p] : Prop extends ReducedCases.{u} p where
  model : ¬ (frobenius k p).Finite → ProjectiveModel k X p

/-- Theorem 7.6. In a putative counterexample the canonical class is
trivial, so descending numerical equivalence is unnecessary. -/
theorem theorem_7_6 (large : 13 ≤ p)
    (inputs : ∀ [Fact p.Prime], Theorem76Inputs k X p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0)) :
    GeomNormal k X := by
  have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le k p (by omega)⟩
  by_cases finite : (frobenius k p).Finite
  · exact theorem_7_6_of_finite large finite inputs.toReducedCases h can deg
  by_contra bad
  have num := (numTrivial_mk ω).mpr deg
  have triv := line_trivial_ge_seven (by omega : 7 ≤ p) h can num bad num
  exact bad (normalOfSmallModel ((inputs.model finite).small h can triv)
    (inputs.toReducedCases.small large))

end Surfaces.Geonormal
