/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ValuationCenters
public import Surfaces.Eff.DenseGraph
public import Surfaces.Eff.StalkBound
public import Surfaces.Eff.ChartFreeness
public import Surfaces.Eff.BlowupRegular
public import Surfaces.Eff.RegularVanishing
public import Surfaces.Red.Models.Resolution.Strict

/-! # Detecting nonprincipal stalks by the graph of two modifications -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData Surfaces.Red

namespace Surfaces.Eff

universe u

variable {G X Y Z : Scheme.{u}}

private theorem finite_pair (f : X ⟶ Y) [IsProper f] (g : Z ⟶ Y)
    (x : X) (cl : IsClosed {x}) {S : Set Z} (fin : S.Finite) :
    ((pullback.fst f g ⁻¹' {x}) ∩ (pullback.snd f g ⁻¹' S)).Finite := by
  let a := X.fromSpecResidueField x
  have : IsClosedImmersion a := isClosed_singleton_iff_isClosedImmersion.mp cl
  have : LocallyQuasiFinite (a ≫ f) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  have := IsFinite.of_isProper_of_locallyQuasiFinite (a ≫ f)
  let p := pullback.fst f g
  let q := pullback.snd f g
  have sq : IsPullback (p.fiberToSpecResidueField x) (p.fiberι x) a p :=
    (IsPullback.of_hasPullback p a).flip
  have : IsFinite (p.fiberι x ≫ q) :=
    MorphismProperty.of_isPullback (sq.paste_vert (IsPullback.of_hasPullback f g))
      inferInstance
  apply (((p.fiberι x ≫ q).finite_preimage fin).image (p.fiberι x)).subset
  rintro w ⟨h, hw⟩
  obtain ⟨v, rfl⟩ : w ∈ Set.range (p.fiberι x) := by rw [p.range_fiberι]; exact h
  exact ⟨v, hw, rfl⟩

private theorem finite_closed_points [IsNoetherian Z] {S : Set Z} (cl : IsClosed S)
    (pts : ∀ z ∈ S, IsClosed {z}) : S.Finite := by
  obtain ⟨T, fin, closed, irr, rfl⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible cl
  apply fin.sUnion
  intro t ht
  have g := (irr t ht).isGenericPoint_genericPoint (closed t ht)
  have c := pts _ (Set.mem_sUnion_of_mem g.mem ht)
  rw [← show closure _ = t from g, c.closure_eq]
  exact Set.finite_singleton _

private theorem graph_nonclosed [IsNoetherian Z] (f : X ⟶ Y) [IsProper f] (g : Z ⟶ Y)
    (m : G ⟶ pullback f g) [IsClosedImmersion m]
    (x : X) (cl : IsClosed {x}) (inf : ¬ ((m ≫ pullback.fst f g) ⁻¹' {x}).Finite) :
    ∃ w : G, (m ≫ pullback.fst f g) w = x ∧ ¬ IsClosed {(m ≫ pullback.snd f g) w} := by
  by_contra! all
  let p := m ≫ pullback.fst f g
  let q := m ≫ pullback.snd f g
  have fin : (q '' (p ⁻¹' {x})).Finite := by
    apply finite_closed_points (q.isClosedMap _ (cl.preimage p.continuous))
    rintro _ ⟨w, hw, rfl⟩
    exact all w hw
  apply inf
  apply Set.Finite.of_finite_image (f := m) _ m.isClosedEmbedding.injective.injOn
  apply (finite_pair f g x cl fin).subset
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨hw, w, hw, rfl⟩

private theorem stalk_iso (p : G ⟶ X) (w : G) (mem : p w ∈ p.isoLocus) :
    IsIso (p.stalkMap w) := by
  let U := p.isoLocus
  let a : (p ⁻¹ᵁ U).toScheme := ⟨w, mem⟩
  have : IsOpenImmersion ((p ⁻¹ᵁ U).ι ≫ p) := by rw [← morphismRestrict_ι]; infer_instance
  have s : IsIso (((p ⁻¹ᵁ U).ι ≫ p).stalkMap a) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at s
  have s2 : IsIso (p.stalkMap ((p ⁻¹ᵁ U).ι a) ≫ (p ⁻¹ᵁ U).ι.stalkMap a) := s
  exact IsIso.of_isIso_comp_right (p.stalkMap ((p ⁻¹ᵁ U).ι a)) ((p ⁻¹ᵁ U).ι.stalkMap a)

private theorem principal_on_iso (p : G ⟶ X) [IsModification p]
    (J : X.IdealSheafData) (pr : ∀ w, ((J.comap p).stalkIdeal w).IsPrincipal)
    (x : X) (mem : x ∈ p.isoLocus) : (J.stalkIdeal x).IsPrincipal := by
  obtain ⟨w, rfl⟩ := p.surjective x
  have := stalk_iso p w mem
  let e := (asIso (p.stalkMap w)).commRingCatIsoToRingEquiv
  have h := pr w
  rw [stalkIdeal_comap] at h
  change ((J.stalkIdeal (p w)).map e.toRingHom).IsPrincipal at h
  have b : ((((J.stalkIdeal (p w)).map e.toRingHom).map e.symm.toRingHom).IsPrincipal) :=
    inferInstance
  rw [Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
    RingHom.ext fun r ↦ e.symm_apply_apply r, Ideal.map_id] at b
  exact b

private theorem infinite_bad_fiber [IsIntegral G] [IsIntegral X] [IsNormalScheme X]
    (p : G ⟶ X) [IsModification p] (J : X.IdealSheafData)
    (pr : ∀ w, ((J.comap p).stalkIdeal w).IsPrincipal)
    (x : X) (bad : ¬ (J.stalkIdeal x).IsPrincipal) : ¬ (p ⁻¹' {x}).Finite := by
  intro fin
  obtain ⟨U, hx, _⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton p x fin
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : IsModification (p ∣_ U) := flat_modification (isPullback_morphismRestrict p U).flip
  exact bad (principal_on_iso p J pr x (p.mem_isoLocus_iff.mpr
    ⟨U, hx, IsModification.isIso_of_isFinite (p ∣_ U)⟩))

private theorem pull_principal (p : G ⟶ X) (J : X.IdealSheafData)
    (w : G) (h : (J.stalkIdeal (p w)).IsPrincipal) :
    ((J.comap p).stalkIdeal w).IsPrincipal := by
  rw [stalkIdeal_comap]
  infer_instance

private theorem cartier_principal (I : Y.IdealSheafData) (cart : I.IsEffectiveCartier)
    (y : Y) : (I.stalkIdeal y).IsPrincipal := by
  obtain ⟨U, hy, a, e⟩ := cart.locallyPrincipal y
  rw [stalkIdeal_eq_map _ U y hy, e, Ideal.map_span, Set.image_singleton]
  infer_instance

private theorem common_graph [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [TopologicalSpace.NoetherianSpace X] [Y.IsSeparated]
    (f : X ⟶ Y) [IsModification f] (g : Z ⟶ Y) [IsModification g] :
    ∃ (G : Scheme.{u}) (_ : IsIntegral G) (m : G ⟶ pullback f g),
      IsClosedImmersion m ∧ IsModification (m ≫ pullback.fst f g) ∧
        IsModification (m ≫ pullback.snd f g) := by
  have : IsIso f.functionFieldMap :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Modification.bijective f)
  have : IsIso g.functionFieldMap :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Modification.bijective g)
  have := QuadraticTransform.stalk_flat X (genericPoint X)
  have := QuadraticTransform.stalk_flat Z (genericPoint Z)
  let i := inv (Spec.map f.functionFieldMap) ≫ X.fromSpecStalk (genericPoint X)
  let j := inv (Spec.map g.functionFieldMap) ≫ Z.fromSpecStalk (genericPoint Z)
  have e : i ≫ f = j ≫ g := by
    unfold i j
    rw [Category.assoc, Category.assoc, ← f.SpecMap_functionFieldMap_fromSpecStalk,
      ← g.SpecMap_functionFieldMap_fromSpecStalk, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc]
  obtain ⟨G, int, m, cl, _, a, b, _⟩ := dense_graph f g i j e
  exact ⟨G, int, m, cl, a, b⟩

private theorem center_map [IsIntegral G] [IsIntegral Z]
    (p : G ⟶ X) (q : G ⟶ Z) [IsModification q] (w : G)
    [ValuationRing (Z.presheaf.stalk (q w))] :
    ∃ l : Spec (Z.presheaf.stalk (q w)) ⟶ G, l ≫ q = Z.fromSpecStalk (q w) ∧
      (l ≫ p) (IsLocalRing.closedPoint _) = p w := by
  have := stalk_iso q w (q.mem_isoLocus_iff.mpr (Modification.iso_near q (q w)))
  let a := Spec.map (q.stalkMap w)
  refine ⟨inv a ≫ G.fromSpecStalk w, ?_, ?_⟩
  · rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, IsIso.inv_hom_id_assoc]
  · have eq : a (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint _ := Spec_closedPoint
    rw [← eq,
      ← Scheme.Hom.comp_apply a _ (IsLocalRing.closedPoint _ : Spec (G.presheaf.stalk w)),
      Category.assoc, IsIso.hom_inv_id_assoc]
    exact congrArg p Scheme.fromSpecStalk_closedPoint

/-- A nonprincipal closed stalk on a normal modification is detected by a
divisorial valuation on any normal modification principalizing the ideal. -/
theorem graph_detects_bad_stalk {k : Type u} [Field k]
    {base : Y ⟶ Spec (.of k)} (h : RationalModel base)
    [IsIntegral X] [IsNormalScheme X] (f : X ⟶ Y) [IsModification f]
    [IsIntegral Z] [IsNormalScheme Z] (g : Z ⟶ Y) [IsModification g]
    (I : Y.IdealSheafData) (cart : (I.comap g).IsEffectiveCartier)
    (x : X) (cl : IsClosed {x}) (bad : ¬ ((I.comap f).stalkIdeal x).IsPrincipal) :
    ∃ z : CodimensionOnePoint Z, g (z : Z) ∉ g.isoLocus ∧
      ∃ l : Spec (Z.presheaf.stalk (z : Z)) ⟶ X,
        l ≫ f = Z.fromSpecStalk (z : Z) ≫ g ∧
        l (IsLocalRing.closedPoint _) = x := by
  have := h.integral
  have := h.proper
  have := Scheme.IsSeparated.of_isSeparated base
  have := isNoetherian_of_finiteType (f ≫ base)
  have := isNoetherian_of_finiteType (g ≫ base)
  obtain ⟨G, int, m, closed, a, b⟩ := common_graph f g
  let p := m ≫ pullback.fst f g
  let q := m ≫ pullback.snd f g
  have eq : p ≫ f = q ≫ g := by
    unfold p q
    rw [Category.assoc, Category.assoc, pullback.condition]
  have pr (w : G) : (((I.comap f).comap p).stalkIdeal w).IsPrincipal := by
    rw [← comap_comp, eq, comap_comp]
    exact pull_principal q _ w (cartier_principal _ cart _)
  obtain ⟨w, hw, nc⟩ := graph_nonclosed f g m x cl (infinite_bad_fiber p _ pr x bad)
  change p w = x at hw
  have image : g (q w) = f x := by
    rw [← hw]
    exact congrArg (fun r : G ⟶ Y ↦ r w) eq.symm
  have out : g (q w) ∉ g.isoLocus := by
    rw [image]
    exact fun mem ↦ bad (pull_principal f I x
      (principal_on_iso g I (cartier_principal _ cart) (f x) mem))
  have ng : q w ≠ genericPoint Z := by
    intro e
    apply out
    rw [e, g.genericPoint_eq_of_isDominant]
    have : Nonempty g.isoLocus := (IsModification.dense_isoLocus g).nonempty.to_subtype
    exact Scheme.genericPoint_mem _
  let _ : Z.Over (Spec (.of k)) := ⟨g ≫ base⟩
  have : IsProper (Z ↘ Spec (.of k)) := inferInstanceAs (IsProper (g ≫ base))
  have dim := ((IsModification.birational g).topologicalKrullDim_eq_of_locallyOfFiniteType
    (Z ↘ Spec (.of k)) base).trans h.dim
  have cod := prime_of_dimension_two k dim ng nc
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ cod
  obtain ⟨l, fac, center⟩ := center_map p q w
  refine ⟨⟨q w, cod⟩, out, l ≫ p, ?_, center.trans hw⟩
  rw [Category.assoc, eq, ← Category.assoc, fac]

/-- A tower of blowups at singular closed points makes the total transform of
a nonzero ideal principal at every singular closed point of the final surface. -/
theorem RationalModel.principal_at_singular {k : Type u} [Field k]
    {base : Y ⟶ Spec (.of k)} (h : RationalModel base)
    (I : Y.IdealSheafData) (nz : I ≠ ⊥) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Y), SingularPointTower f ∧
      ∀ x : X, IsClosed {x} → ¬ IsRegularLocalRing (X.presheaf.stalk x) →
        ((I.comap f).stalkIdeal x).IsPrincipal := by
  obtain ⟨Z, int, norm, g, mg, cart, X, f, t, pr⟩ := h.principal_at_exceptional_centers I nz
  obtain ⟨mf, model⟩ := h.tower t.closed
  have := model.integral
  have := model.normal
  refine ⟨X, f, t, ?_⟩
  intro x cl sing
  by_contra bad
  obtain ⟨z, out, l, fac, rfl⟩ := graph_detects_bad_stalk h f g I cart x cl bad
  exact bad (pr z out l fac cl sing)

/-- Singular point towers are closed under concatenation. -/
theorem SingularPointTower.comp {f : X ⟶ Y} {g : Z ⟶ X}
    (u : SingularPointTower g) (t : SingularPointTower f) : SingularPointTower (g ≫ f) := by
  induction u with
  | id => rwa [Category.id_comp]
  | step _ x cl sing ih =>
    rw [Category.assoc]
    exact .step ih x cl sing

/-- A singular point upstairs lies over a singular point downstairs. -/
theorem SingularPointTower.singular_image {f : X ⟶ Y} (t : SingularPointTower f)
    (x : X) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x)) :
    ¬ IsRegularLocalRing (Y.presheaf.stalk (f x)) := by
  induction t with
  | id => exact sing
  | @step W r _ y cl bad ih =>
    let b := (W.fromSpecResidueField y).ker.blowupToBase
    apply ih (b x)
    by_cases e : b x = y
    · rwa [e]
    have := (QuadraticTransform.off_center y cl).2 x e
    intro reg
    exact sing (IsRegularLocalRing.of_ringEquiv
      (asIso (b.stalkMap x)).commRingCatIsoToRingEquiv)

/-- One singular point tower works for any finite collection of ideals. -/
theorem RationalModel.simultaneous_at_singular {k : Type u} [Field k]
    {base : Y ⟶ Spec (.of k)} (h : RationalModel base)
    {ι : Type*} (I : ι → Y.IdealSheafData) (s : Finset ι) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Y), SingularPointTower f ∧
      ∀ x : X, IsClosed {x} → ¬ IsRegularLocalRing (X.presheaf.stalk x) →
        ∀ i ∈ s, (((I i).comap f).stalkIdeal x).IsPrincipal := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, .id, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨X, f, t, pr⟩ := ih
    have model := (h.tower t.closed).2
    by_cases zero : (I i).comap f = ⊥
    · refine ⟨X, f, t, ?_⟩
      intro x cl sing j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [zero, stalkIdeal_bot]
        infer_instance
      exact pr x cl sing j hj
    obtain ⟨Z, g, u, nextPr⟩ := model.principal_at_singular _ zero
    have := (model.tower u.closed).1
    refine ⟨Z, g ≫ f, u.comp t, ?_⟩
    intro z cl sing j hj
    rw [comap_comp]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact nextPr z cl sing
    have closed : IsClosed {g z} := by simpa using g.isClosedMap _ cl
    exact pull_principal g _ z (pr _ closed (u.singular_image z sing) j hj)

/-- For freeness on a chart, principality at the image of the test point suffices. -/
theorem free_on_principal_stalk {V : Scheme.{u}} {U : Y.Opens}
    [IsNoetherian Y] [IsIntegral Y] [Nonempty U] [IsIntegral V]
    (h : IsAffineOpen U) (I : Ideal Γ(Y, U)) (nz : I ≠ ⊥)
    (g : Z ⟶ Y) (j : V ⟶ Z) (q : V ⟶ Spec Γ(Y, U)) [IsDominant q]
    (sq : j ≫ g = q ≫ h.fromSpec) (x : V)
    (pr : (((chartIdeal h I).comap g).stalkIdeal (j x)).IsPrincipal)
    {T : Type u} [AddCommGroup T] [Module (V.presheaf.stalk x) T] [Nontrivial T]
    [Module.IsTorsionFree (V.presheaf.stalk x) T]
    (a : I → T)
    (lin : ∀ (r : Γ(Y, U)) (z : I),
      a (r • z) = (Spec.preimage (V.fromSpecStalk x ≫ q)).hom r • a z)
    (gen : Submodule.span (V.presheaf.stalk x) (Set.range a) = ⊤) :
    Nonempty (V.presheaf.stalk x ≃ₗ[V.presheaf.stalk x] T) := by
  have loc := pull_principal j _ x pr
  rw [← comap_comp, sq, comap_comp, chartIdeal_restrict, affine_total_transform] at loc
  exact principal_transform_free _ (chart_stalk_injective q x) I nz loc a lin gen

open Scheme.Modules CanonicalExistence in
/-- Over an infinite field the principalizing tower also carries the surjective
dualizing comparison with isomorphic adjoint. -/
theorem RationalModel.principalizing_comparison {k : Type u} [Field k] [Infinite k]
    [Y.Over (Spec (.of k))] (h : RationalModel (Y ↘ Spec (.of k)))
    (M : Y.Modules) [M.IsFinitePresentation] (can : DualizingAt k Y 2 M)
    {ι : Type*} (I : ι → Y.IdealSheafData) (s : Finset ι) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Y), SingularPointTower f ∧
      (∀ x : X, IsClosed {x} → ¬ IsRegularLocalRing (X.presheaf.stalk x) →
        ∀ i ∈ s, (((I i).comap f).stalkIdeal x).IsPrincipal) ∧
      let _ : X.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
      ∃ (N : X.Modules) (_ : N.IsFinitePresentation) (_ : DualizingAt k X 2 N)
        (a : (Scheme.Modules.pullback f).obj M ⟶ N), Epi a ∧
        IsIso ((pullbackPushforwardAdjunction f).homEquiv M N a) := by
  obtain ⟨X, f, t, pr⟩ := h.simultaneous_at_singular I s
  exact ⟨X, f, t, pr, h.singular_tower_comparison M can t⟩

end Surfaces.Eff
