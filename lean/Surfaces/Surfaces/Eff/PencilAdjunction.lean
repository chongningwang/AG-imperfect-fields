/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilBound

/-! # Generation and vanishing under the Cartier presentation hypothesis -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

open CartierResidue

variable {k : Type u} [Field k]

private theorem adjunction_on_neighborhood {X Z : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsNoetherian X] (I : X.IdealSheafData)
    (d : I.IsEffectiveCartier) (e : Z ≅ I.subscheme) (i : Z ⟶ X)
    (fac : e.hom ≫ I.subschemeι = i)
    {N : X.Modules} [N.IsFinitePresentation] (can : DualizingAt k X 2 N)
    (two : ∀ A : I.subscheme.Modules, A.IsQuasicoherent → Subsingleton (Cohomology A 2))
    (present : ∀ M : I.subscheme.Modules, M.IsFinitePresentation →
      ∃ (A : X.Modules) (_ : A.IsFinitePresentation) (p : A ⟶ (pushforward I.subschemeι).obj M),
        Epi p ∧ ∀ x, cohomologyMap p 1 x = 0) :
    let _ : Z.Over (Spec (.of k)) := ⟨i ≫ X ↘ Spec (.of k)⟩
    DualizingAt k Z 1 ((Scheme.Modules.pullback i).obj (N ⊗ d.toInvertibleSheaf.dual.obj)) := by
  subst i
  intro over
  let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
  have : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : e.hom.IsOver (Spec (.of k)) := ⟨(Category.assoc _ _ _).symm⟩
  have := isNoetherian_of_finiteType I.subschemeι
  let T := N ⊗ d.toInvertibleSheaf.dual.obj
  have : T.IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  let W := (Scheme.Modules.pullback I.subschemeι).obj T
  have hw : DualizingAt k I.subscheme 1 W := adjunction_of_presentations I d can two present
  have := unit_iso e W
  obtain ⟨t, ht⟩ := hw.iso (asIso ((pullbackPushforwardAdjunction e.hom).unit.app W)).symm
  apply DualizingAt.iso _ ((pullbackComp e.hom I.subschemeι).app T).symm
  exact transport e.hom (W := (Scheme.Modules.pullback e.hom).obj W) t
    fun M _ ↦ ht _ inferInstance

namespace Pencil

open FiniteDuality

theorem layers_of_pencil {K : Type u} [Field K] {E X : Scheme.{u}}
    [E.Over (Spec (.of K))] (p : E ⟶ projectiveLine K) [p.IsOver (Spec (.of K))] [IsFinite p]
    (J : X.IdealSheafData) (d : J.IsEffectiveCartier) (i : E ⟶ X)
    (e : ((InvertibleSheaf.pullback i).obj d.toInvertibleSheaf).obj ≅
      (Scheme.Modules.pullback p).obj (twistOne K).obj)
    (s : (ShortComplex.cokernelSequence (unitMap p)).Splitting)
    {I : Type u} [Finite I] (q : quotient p ≅ ∐ (fun _ : I ↦ (twistOne K).dual.obj))
    {W : E.Modules} [W.IsFinitePresentation] (hw : DualizingAt K E 1 W)
    (n : ℕ) {A : E.Modules} [A.IsQuasicoherent]
    (r : A ≅ (Scheme.Modules.pullback i).obj (J ^ (n + 1)).sheaf ⊗ W) :
    Subsingleton (Cohomology A 1) := by
  obtain ⟨t, _, iso⟩ := duality p hw
  obtain ⟨a⟩ := dual_summands p s q (asIso (comparison p t))
  obtain ⟨b⟩ := pullback_power p J d i e (n + 1)
  exact layer_vanishing p a ((n + 1 : ℕ) : ℤ) (by omega) b r

end Pencil

/-- The first adjoint twist also detects embedding dimension three
when the dualizing sheaf restricts trivially to the exceptional scheme. -/
theorem RationalModel.exceptional_pencil_control [Infinite k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let I := J.comap f
    let i := (I.comap V.ι).subschemeι ≫ V.ι
    let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    ∀ (N : J.blowup.Modules) [N.IsFinitePresentation], DualizingAt k J.blowup 2 N →
      (∀ M : I.subscheme.Modules, M.IsFinitePresentation →
        ∃ (A : J.blowup.Modules) (_ : A.IsFinitePresentation)
          (p : A ⟶ (pushforward I.subschemeι).obj M), Epi p ∧ ∀ x, cohomologyMap p 1 x = 0) →
      (¬ IsRegularLocalRing (Y.presheaf.stalk y) →
        GeneratedBySections ((Scheme.Modules.pullback i).obj N) ∧
        (Nonempty ((Scheme.Modules.pullback i).obj N ≅ 𝟙_ (I.comap V.ι).subscheme.Modules) →
          embeddingDim y = 3)) ∧
      ∀ n, Subsingleton (Cohomology
        ((Scheme.Modules.pullback i).obj (vanishingOrder i N n)) 1) := by
  intro J f V I i over N fp can present
  let d : I.IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase
  let E := (I.comap V.ι).subscheme
  let L := (InvertibleSheaf.pullback i).obj d.toInvertibleSheaf
  have sub : (I.support : Set J.blowup) ⊆ V := by
    have eq : (J.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
      (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
    unfold I
    rw [Scheme.IdealSheafData.support_comap]
    intro x hx
    change f x ∈ (J.support : Set Y) at hx
    rw [eq, Set.mem_singleton_iff] at hx
    exact show f x ∈ U.val from hx.symm ▸ hy
  have : IsClosedImmersion i := restricted_closed I V sub
  obtain ⟨a, fac⟩ := neighborhood_iso I V sub
  have := (h.point y cl).2.proper
  have := isNoetherian_of_finiteType (f ≫ Y ↘ Spec (.of k))
  let _ := point_maximal y cl U hy
  let _ := Ideal.Quotient.field (J.ideal U)
  let K := Γ(Y, U.val) ⧸ J.ideal U
  obtain ⟨es, proper, dim, ample, con, degree, van, _⟩ :=
    h.exceptional_constants_degree y cl U hy
  have two : ∀ A : I.subscheme.Modules, A.IsQuasicoherent → Subsingleton (Cohomology A 2) :=
    fun A _ ↦ compare_two a (fun B _ ↦ curve_two (K := K) ample dim B) A
  let _ : E.Over (Spec (.of k)) := ⟨i ≫ J.blowup ↘ Spec (.of k)⟩
  have : IsProper (E ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (i ≫ f ≫ Y ↘ Spec (.of k)))
  let T := N ⊗ d.toInvertibleSheaf.dual.obj
  have : T.IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := J.blowup.sheaf)
  let W := (Scheme.Modules.pullback i).obj T
  have hw : DualizingAt k E 1 W := adjunction_on_neighborhood I d a i fac can two present
  have dual : DualizingAt K E 1 W := hw.of_exact_constants ample con
  obtain ⟨x, z, cov, hx, hz⟩ := h.exceptional_pencil_cover y cl U hy
  obtain ⟨p, po, fin, ex, ez, hp⟩ := Pencil.finite_map_with_ratios K L x z cov hx hz
  obtain ⟨e⟩ := Pencil.pullback_iso p L x z cov ex ez hp
  obtain ⟨h₀, h₁⟩ := Pencil.quotient_acyclic p dim con.surjective van
  obtain ⟨⟨s⟩, A, finA, rank, ⟨q⟩⟩ := Pencil.decomposition p dim L e h₀ h₁
  constructor
  · intro sing
    let B := I.comap V.ι
    let D := (InvertibleSheaf.pullback B.subschemeι).obj (d.comap V.ι).toInvertibleSheaf
    have eq : L.eulerDegree K = D.eulerDegree K := by
      apply InvertibleSheaf.eulerDegree_congr
      change (Scheme.Modules.pullback i).obj d.toInvertibleSheaf.obj ≅
        (Scheme.Modules.pullback B.subschemeι).obj (d.comap V.ι).toInvertibleSheaf.obj
      rw [d.toInvertibleSheaf_obj, (d.comap V.ι).toInvertibleSheaf_obj]
      exact ((pullbackComp B.subschemeι V.ι).app I.sheaf).symm ≪≫
        (Scheme.Modules.pullback B.subschemeι).mapIso (asIso (I.pullbackSheafHom V.ι))
    have deg : D.eulerDegree K = (embeddingDim y : ℤ) - 1 := degree
    obtain ⟨lo, reg⟩ := h.embedding_bounds y cl
    have ne := mt reg.mp sing
    have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    have := tensor_equivalence I d
    let u : I.sheaf ⊗ T ≅ N := asIso ((twistAdj I d).counit.app N)
    let F := Scheme.Modules.pullback i
    let r : F.obj N ≅ F.obj I.sheaf ⊗ W :=
      F.mapIso u.symm ≪≫ asIso (Functor.OplaxMonoidal.δ F I.sheaf T)
    rw [← d.toInvertibleSheaf_obj] at r
    refine ⟨Pencil.adjoint_generated p dual s q L e r, ?_⟩
    rintro ⟨triv⟩
    have : Nonempty E := by
      by_contra! empty
      have zdim := topologicalKrullDim_zero_of_discreteTopology E
      change topologicalKrullDim E = 1 at dim
      rw [dim] at zdim
      norm_num at zdim
    have le := Pencil.adjoint_bound p con.surjective dual e s q (r.symm ≪≫ triv)
    omega
  intro n
  obtain ⟨r⟩ := (h.exceptional_sequence y cl U hy N can).2.2 n
  have := vanishingOrder_fp i N n
  exact Pencil.layers_of_pencil p I d i e s q dual n r

theorem RationalModel.exceptional_pencil_conclusions [Infinite k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let I := J.comap f
    let i := (I.comap V.ι).subschemeι ≫ V.ι
    let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    ∀ (N : J.blowup.Modules) [N.IsFinitePresentation], DualizingAt k J.blowup 2 N →
      (∀ M : I.subscheme.Modules, M.IsFinitePresentation →
        ∃ (A : J.blowup.Modules) (_ : A.IsFinitePresentation)
          (p : A ⟶ (pushforward I.subschemeι).obj M), Epi p ∧ ∀ x, cohomologyMap p 1 x = 0) →
      (¬ IsRegularLocalRing (Y.presheaf.stalk y) →
        GeneratedBySections ((Scheme.Modules.pullback i).obj N)) ∧
      ∀ n, Subsingleton (Cohomology
        ((Scheme.Modules.pullback i).obj (vanishingOrder i N n)) 1) := by
  intro J f V I i over N fp can present
  obtain ⟨control, van⟩ := h.exceptional_pencil_control y cl U hy N can present
  exact ⟨fun sing ↦ (control sing).1, van⟩

/-- Once the presentations for Cartier adjunction are available, every exceptional
layer in the point comparison has vanishing first cohomology. -/
theorem RationalModel.exceptional_layer_vanishing [Infinite k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let I := J.comap f
    let i := (I.comap V.ι).subschemeι ≫ V.ι
    let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    ∀ (N : J.blowup.Modules) [N.IsFinitePresentation], DualizingAt k J.blowup 2 N →
      (∀ M : I.subscheme.Modules, M.IsFinitePresentation →
        ∃ (A : J.blowup.Modules) (_ : A.IsFinitePresentation)
          (p : A ⟶ (pushforward I.subschemeι).obj M), Epi p ∧ ∀ x, cohomologyMap p 1 x = 0) →
      ∀ n, Subsingleton (Cohomology
        ((Scheme.Modules.pullback i).obj (vanishingOrder i N n)) 1) := by
  intro J f V I i over N fp can present
  exact (h.exceptional_pencil_conclusions y cl U hy N can present).2

theorem RationalModel.point_comparison_of_presentations [Infinite k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (h : RationalModel (Y ↘ Spec (.of k))) (y : Y) (cl : IsClosed {y})
    (U : Y.affineOpens) (hy : y ∈ U.val)
    (M : Y.Modules) [M.IsFinitePresentation] (can : DualizingAt k Y 2 M) :
    let I := (Y.fromSpecResidueField y).ker
    let f := I.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let i := ((I.comap f).comap V.ι).subschemeι ≫ V.ι
    let _ : I.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    (∀ F : (I.comap f).subscheme.Modules, F.IsFinitePresentation →
      ∃ (A : I.blowup.Modules) (_ : A.IsFinitePresentation)
        (p : A ⟶ (pushforward (I.comap f).subschemeι).obj F), Epi p ∧
        ∀ x, cohomologyMap p 1 x = 0) →
    ∃ (N : I.blowup.Modules) (_ : N.IsFinitePresentation) (_ : DualizingAt k I.blowup 2 N)
      (a : (Scheme.Modules.pullback f).obj M ⟶ N),
      IsIso ((pullbackPushforwardAdjunction f).homEquiv M N a) ∧
      IsIso ((restrictFunctor (f ⁻¹ᵁ f.isoLocus).ι).map a) ∧
      (GeneratedBySections ((Scheme.Modules.pullback i).obj N) →
        (∃ d : ℕ, 1 ≤ d ∧ Subsingleton (Cohomology ((vanishingOrder i N d).restrict V.ι) 1)) →
        Subsingleton (Cohomology (N.restrict V.ι) 1) ∧ Epi a) := by
  intro I f V i over present
  obtain ⟨N, fp, dual, a, iso, away, test⟩ := h.point_dualizing_comparison y cl U hy M can
  exact ⟨N, fp, dual, a, iso, away, fun gen ↦
    test gen (h.exceptional_layer_vanishing y cl U hy N dual present)⟩

/-- At a singular point generation follows from the pencil. Only presentations and
vanishing at one positive order are needed for surjectivity. -/
theorem RationalModel.singular_pencil_comparison [Infinite k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (h : RationalModel (Y ↘ Spec (.of k))) (y : Y) (cl : IsClosed {y})
    (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y)) (U : Y.affineOpens) (hy : y ∈ U.val)
    (M : Y.Modules) [M.IsFinitePresentation] (can : DualizingAt k Y 2 M) :
    let I := (Y.fromSpecResidueField y).ker
    let f := I.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let i := ((I.comap f).comap V.ι).subschemeι ≫ V.ι
    let _ : I.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    (∀ F : (I.comap f).subscheme.Modules, F.IsFinitePresentation →
      ∃ (A : I.blowup.Modules) (_ : A.IsFinitePresentation)
        (p : A ⟶ (pushforward (I.comap f).subschemeι).obj F), Epi p ∧
        ∀ x, cohomologyMap p 1 x = 0) →
    ∃ (N : I.blowup.Modules) (_ : N.IsFinitePresentation) (_ : DualizingAt k I.blowup 2 N)
      (a : (Scheme.Modules.pullback f).obj M ⟶ N),
      IsIso ((pullbackPushforwardAdjunction f).homEquiv M N a) ∧
      IsIso ((restrictFunctor (f ⁻¹ᵁ f.isoLocus).ι).map a) ∧
      ((∃ d : ℕ, 1 ≤ d ∧ Subsingleton (Cohomology ((vanishingOrder i N d).restrict V.ι) 1)) →
        Subsingleton (Cohomology (N.restrict V.ι) 1) ∧ Epi a) := by
  intro I f V i over present
  obtain ⟨N, fp, dual, a, iso, away, test⟩ := h.point_dualizing_comparison y cl U hy M can
  obtain ⟨gen, layers⟩ := h.exceptional_pencil_conclusions y cl U hy N dual present
  exact ⟨N, fp, dual, a, iso, away, test (gen sing) layers⟩

end Surfaces.Eff
