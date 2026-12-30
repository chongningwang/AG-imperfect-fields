/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CrepantPoint

/-! # Singular centres on rational surfaces with a canonical line bundle -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open Scheme.IdealSheafData MonoidalCategory

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}}

theorem RationalModel.singular_closed {base : Y ⟶ Spec (.of k)} (h : RationalModel base)
    (y : Y) (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y)) : IsClosed {y} := by
  let _ : Y.Over (Spec (.of k)) := ⟨base⟩
  have := h.integral
  have := h.normal
  have := h.proper
  have : LocallyOfFiniteType (Y ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType base)
  have := LocallyOfFiniteType.isLocallyNoetherian base
  by_contra nc
  apply sing
  by_cases eq : y = genericPoint Y
  · subst y
    exact inferInstanceAs (IsRegularLocalRing Y.functionField)
  have := IsNormalScheme.isDiscreteValuationRing_stalk y (prime_of_dimension_two k h.dim eq nc)
  infer_instance

variable [Infinite k] [Y.Over (Spec (.of k))]

/-- Crepancy makes the dualizing sheaf trivial on the exceptional curve.
The first adjoint twist then bounds the embedding dimension. -/
theorem RationalModel.embedding_three (h : RationalModel (Y ↘ Spec (.of k)))
    (L : InvertibleSheaf Y) (can : IsCanonical k Y L)
    (y : Y) (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y)) :
    embeddingDim y = 3 := by
  have cl := h.singular_closed y sing
  obtain ⟨W, aff, hy, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let U : Y.affineOpens := ⟨W,aff⟩
  let J := (Y.fromSpecResidueField y).ker
  let f := J.blowupToBase
  let V := f ⁻¹ᵁ W
  let B := (J.comap f).comap V.ι
  let i := B.subschemeι ≫ V.ι
  let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
  let N := (InvertibleSheaf.pullback f).obj L
  have c : DualizingAt k J.blowup 2 N.obj := h.crepant_point L can y cl sing
  obtain ⟨control, _⟩ :=
    h.exceptional_pencil_control y cl U hy N.obj c (h.cartier_presentations y cl)
  apply (control sing).2
  have above (x : B.subscheme) : (i ≫ f) x = y := by
    have eq : (J.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
      (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
    have mem : B.subschemeι x ∈ Set.range B.subschemeι := ⟨x,rfl⟩
    unfold B at mem
    rw [range_subschemeι, support_comap, support_comap] at mem
    change (i ≫ f) x ∈ (J.support : Set Y) at mem
    rwa [eq, Set.mem_singleton_iff] at mem
  obtain ⟨e⟩ := trivial_over_point L (i ≫ f) y above
  change Nonempty ((pullback i).obj ((InvertibleSheaf.pullback f).obj L).obj ≅
    𝟙_ B.subscheme.Modules)
  rw [InvertibleSheaf.pullback_obj_obj]
  exact ⟨(pullbackComp i f).app L.obj ≪≫ e⟩

theorem RationalModel.tower_embedding_three (h : RationalModel (Y ↘ Spec (.of k)))
    (L : InvertibleSheaf Y) (can : IsCanonical k Y L)
    {X : Scheme.{u}} {f : X ⟶ Y} (t : SingularPointTower f)
    (x : X) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x)) :
    embeddingDim x = 3 := by
  let _ : X.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
  have model : RationalModel (X ↘ Spec (.of k)) := (h.tower t.closed).2
  exact model.embedding_three _ (h.crepant_tower L can t) x sing

open CategoryTheory.Limits projectiveLine

/-- The exceptional pencil at a singular point has degree two and its
unit inclusion splits with quotient O(-1). -/
theorem RationalModel.double_pencil_with_map (h : RationalModel (Y ↘ Spec (.of k)))
    (M : InvertibleSheaf Y) (can : IsCanonical k Y M)
    (y : Y) (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y))
    (U : Y.affineOpens) (hy : y ∈ U.val) :
    let cl := h.singular_closed y sing
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let E := B.subscheme
    let i := B.subschemeι ≫ V.ι
    let L := (InvertibleSheaf.pullback i).obj
      J.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    let _ := point_maximal y cl U hy
    let _ := Ideal.Quotient.field (J.ideal U)
    let K := Γ(Y, U.val) ⧸ J.ideal U
    ∃ (_ : E.Over (Spec (.of K))) (p : E ⟶ projectiveLine K),
      (∀ a, baseRingToGlobalSections K E (Ideal.Quotient.mk (J.ideal U) a) =
        topRestriction B.subschemeι (chartMap f U a)) ∧
      p.IsOver (Spec (.of K)) ∧ IsFinite p ∧ IsDominant p ∧
      Nonempty (L.obj ≅ (Scheme.Modules.pullback p).obj (Pencil.twistOne K).obj) ∧
      Nonempty (ShortComplex.cokernelSequence (Pencil.unitMap p)).Splitting ∧
      L.eulerDegree K = 2 ∧ Nonempty (Pencil.quotient p ≅ (Pencil.twistOne K).dual.obj) := by
  intro cl J f V B E i L mx fieldI K
  let I := J.comap f
  let d := J.isEffectiveCartier_comap_blowupToBase
  obtain ⟨es, fac, proper, dim, ample, con, degree, van, _⟩ :=
    h.exceptional_constants_degree_with_map y cl U hy
  obtain ⟨x, z, cov, hx, hz⟩ := h.exceptional_pencil_cover y cl U hy
  obtain ⟨p, po, fin, ex, ez, hp⟩ := Pencil.finite_map_with_ratios K L x z cov hx hz
  obtain ⟨e⟩ := Pencil.pullback_iso p L x z cov ex ez hp
  obtain ⟨h₀, h₁⟩ := Pencil.quotient_acyclic p dim con.surjective van
  obtain ⟨⟨s⟩, A, finA, rank, ⟨q⟩⟩ := Pencil.decomposition p dim L e h₀ h₁
  let D := (InvertibleSheaf.pullback B.subschemeι).obj (d.comap V.ι).toInvertibleSheaf
  have eq : L.eulerDegree K = D.eulerDegree K := by
    apply InvertibleSheaf.eulerDegree_congr
    change (Scheme.Modules.pullback i).obj d.toInvertibleSheaf.obj ≅
      (Scheme.Modules.pullback B.subschemeι).obj (d.comap V.ι).toInvertibleSheaf.obj
    rw [d.toInvertibleSheaf_obj, (d.comap V.ι).toInvertibleSheaf_obj]
    exact ((pullbackComp B.subschemeι V.ι).app I.sheaf).symm ≪≫
      (Scheme.Modules.pullback B.subschemeι).mapIso (asIso (I.pullbackSheafHom V.ι))
  have deg : D.eulerDegree K = (embeddingDim y : ℤ) - 1 := degree
  rw [h.embedding_three M can y sing] at deg
  have card : Fintype.card A = 1 := by omega
  obtain ⟨un⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp card
  exact ⟨es, p, fac, po, fin, Pencil.dominant p dim, ⟨e⟩, ⟨s⟩, by omega,
    ⟨q ≪≫ coproductUniqueIso (fun _ : A ↦ (Pencil.twistOne K).dual.obj)⟩⟩

theorem RationalModel.double_pencil (h : RationalModel (Y ↘ Spec (.of k)))
    (M : InvertibleSheaf Y) (can : IsCanonical k Y M)
    (y : Y) (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y))
    (U : Y.affineOpens) (hy : y ∈ U.val) :
    let cl := h.singular_closed y sing
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let E := B.subscheme
    let i := B.subschemeι ≫ V.ι
    let L := (InvertibleSheaf.pullback i).obj
      J.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    let _ := point_maximal y cl U hy
    let _ := Ideal.Quotient.field (J.ideal U)
    let K := Γ(Y, U.val) ⧸ J.ideal U
    ∃ (_ : E.Over (Spec (.of K))) (p : E ⟶ projectiveLine K),
      p.IsOver (Spec (.of K)) ∧ IsFinite p ∧ IsDominant p ∧
      Nonempty (L.obj ≅ (Scheme.Modules.pullback p).obj (Pencil.twistOne K).obj) ∧
      Nonempty (ShortComplex.cokernelSequence (Pencil.unitMap p)).Splitting ∧
      L.eulerDegree K = 2 ∧ Nonempty (Pencil.quotient p ≅ (Pencil.twistOne K).dual.obj) := by
  obtain ⟨es, p, _, hrest⟩ := h.double_pencil_with_map M can y sing U hy
  exact ⟨es, p, hrest⟩

end Surfaces.Eff
