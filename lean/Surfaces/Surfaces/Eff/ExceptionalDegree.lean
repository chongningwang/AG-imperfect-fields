/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PointCotangent
import all Surfaces.Eff.ChartContraction

/-! # Euler degree of the exceptional line over the point residue field -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules Scheme.IdealSheafData

namespace Surfaces.Eff

universe u

variable {X Y : Scheme.{u}} {A : Type u} [CommRing A]

/-- The scalar action on the exceptional scheme is induced by the base chart. -/
theorem quotient_base (I : Ideal A) (φ : A →+* Γ(X, ⊤)) (ker : I ≤ RingHom.ker φ) :
    ∃ _ : X.Over (Spec (.of (A ⧸ I))),
      ∀ a, baseRingToGlobalSections (A ⧸ I) X (Ideal.Quotient.mk I a) = φ a := by
  let q := CommRingCat.ofHom (Ideal.Quotient.lift I φ ker)
  refine ⟨⟨(ΓSpec.adjunction.homEquiv X (.op _)) q.op⟩, fun a ↦ ?_⟩
  rw [baseRingToGlobalSections_apply]
  exact ConcreteCategory.congr_hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := X) q)
    (Ideal.Quotient.mk I a)

private theorem section_dimension (I : Ideal A) [I.IsMaximal]
    [X.Over (Spec (.of (A ⧸ I)))] (φ : A →+* Γ(X, ⊤))
    (fac : ∀ a, baseRingToGlobalSections (A ⧸ I) X (Ideal.Quotient.mk I a) = φ a)
    (P : X.Modules) (M : Type u) [AddCommGroup M] [Module A M] [Module (A ⧸ I) M]
    (act : ∀ a : A, ∀ x : M, Ideal.Quotient.mk I a • x = a • x)
    (e : let _ : Module A Γ(P, ⊤) := Module.compHom _ φ
         Nonempty (M ≃ₗ[A] Γ(P, ⊤))) :
    Module.finrank (A ⧸ I) (Cohomology P 0) = Module.finrank (A ⧸ I) M := by
  let _ := Ideal.Quotient.field I
  let _ : Module A Γ(P, ⊤) := Module.compHom _ φ
  obtain ⟨g⟩ := e
  let t : M ≃ₗ[A ⧸ I] Γ(P, ⊤) :=
    { g.toAddEquiv with
      map_smul' := by
        intro r x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        change g (Ideal.Quotient.mk I a • x) = Ideal.Quotient.mk I a • g x
        rw [act, g.map_smul, base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
          Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply]
        change φ a • g x = X.presheaf.map _ (baseRingToGlobalSections (A ⧸ I) X
          (Ideal.Quotient.mk I a)) • g x
        rw [fac]
        simp }
  exact (cohomologyZeroBaseLinearEquiv (A ⧸ I) X P).finrank_eq.trans t.finrank_eq.symm

private theorem exceptional_euler (I : Ideal A) [I.IsMaximal]
    {B : X.IdealSheafData} (b : B.IsEffectiveCartier)
    [B.subscheme.Over (Spec (.of (A ⧸ I)))] (φ : A →+* Γ(B.subscheme, ⊤))
    (fac : ∀ a, baseRingToGlobalSections (A ⧸ I) B.subscheme (Ideal.Quotient.mk I a) = φ a)
    (sec : ∀ n : ℕ, let P := (pullback B.subschemeι).obj (B ^ n).sheaf
                    let _ : Module A Γ(P, ⊤) := Module.compHom _ φ
                    Nonempty (PowerLayer I n ≃ₗ[A] Γ(P, ⊤)))
    (van : ∀ n : ℕ, Subsingleton (Cohomology ((pullback B.subschemeι).obj (B ^ n).sheaf) 1)) :
    let _ := Ideal.Quotient.field I
    InvertibleSheaf.eulerDegree (A ⧸ I)
      ((InvertibleSheaf.pullback B.subschemeι).obj b.toInvertibleSheaf) =
      (Module.finrank (A ⧸ I) I.Cotangent : ℤ) - 1 := by
  intro fieldI
  let P (n : ℕ) := (pullback B.subschemeι).obj (B ^ n).sheaf
  have d₀ : Module.finrank (A ⧸ I) (Cohomology (P 0) 0) = 1 := by
    refine (section_dimension I φ fac (P 0) (A ⧸ I) (fun _ _ ↦ rfl) ?_).trans
      (Module.finrank_self _)
    obtain ⟨e⟩ := PowerLayer.zero I
    obtain ⟨g⟩ := sec 0
    exact ⟨e.symm.trans g⟩
  have d₁ : Module.finrank (A ⧸ I) (Cohomology (P 1) 0) =
      Module.finrank (A ⧸ I) I.Cotangent := by
    refine section_dimension I φ fac (P 1) I.Cotangent (fun _ _ ↦ rfl) ?_
    obtain ⟨e⟩ := PowerLayer.one I
    obtain ⟨g⟩ := sec 1
    exact ⟨e.symm.trans g⟩
  have v (n : ℕ) : Module.finrank (A ⧸ I) (Cohomology (P n) 1) = 0 := by
    have : Subsingleton (Cohomology (P n) 1) := van n
    exact Module.finrank_zero_of_subsingleton
  let L := (InvertibleSheaf.pullback B.subschemeι).obj b.toInvertibleSheaf
  have eq : L.obj = P 1 := by
    unfold L P
    rw [InvertibleSheaf.pullback_obj_obj, b.toInvertibleSheaf_obj, pow_one]
  have triv : Nonempty ((InvertibleSheaf.trivial B.subscheme).obj ≅ P 0) := by
    unfold P
    rw [pow_zero, one_eq_top]
    exact ⟨InvertibleSheaf.trivialObjIsoUnit _ ≪≫ (pullbackObjUnitIso B.subschemeι).symm ≪≫
      (pullback B.subschemeι).mapIso (asIso (⊤ : X.IdealSheafData).sheafι).symm⟩
  obtain ⟨e⟩ := triv
  rw [InvertibleSheaf.eulerDegree_eq_finrank_sub, eq,
    (cohomologyBaseLinearEquivOfIso (A ⧸ I) e 0).finrank_eq,
    (cohomologyBaseLinearEquivOfIso (A ⧸ I) e 1).finrank_eq, d₀, d₁, v, v]
  simp

private theorem proper_over_point (f : X ⟶ Y) [IsProper f] (U : Y.affineOpens)
    (B : (f ⁻¹ᵁ U.val).toScheme.IdealSheafData) (I : Ideal Γ(Y, U.val))
    [B.subscheme.Over (Spec (.of (Γ(Y, U.val) ⧸ I)))]
    (fac : ∀ a, baseRingToGlobalSections (Γ(Y, U.val) ⧸ I) B.subscheme (Ideal.Quotient.mk I a) =
        topRestriction B.subschemeι (chartMap f U a)) :
    IsProper (B.subscheme ↘ Spec (.of (Γ(Y, U.val) ⧸ I))) := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let g := B.subscheme ↘ Spec (.of (Γ(Y, U.val) ⧸ I))
  have chart : chartMap f U = U.val.topIso.inv ≫ (f ∣_ U.val).appTop := by
    have e : U.val.ι.appLE U.val ⊤ (by simp) = U.val.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    rw [← e]
    have a := Scheme.Hom.appLE_comp_appLE (f ∣_ U.val) U.val.ι U.val ⊤ ⊤
      (by simp) (by simp)
    have c {p q : (f ⁻¹ᵁ U.val).toScheme ⟶ Y} (h : p = q)
        (e : ⊤ ≤ p ⁻¹ᵁ U.val) (e' : ⊤ ≤ q ⁻¹ᵁ U.val) :
        p.appLE U.val ⊤ e = q.appLE U.val ⊤ e' := by subst q; rfl
    have t (g : (f ⁻¹ᵁ U.val).toScheme ⟶ U.val.toScheme) :
        g.appLE ⊤ ⊤ (by simp) = g.appTop := g.appLE_eq_app
    rw [t] at a
    unfold chartMap
    exact (c (morphismRestrict_ι f U.val).symm (by simp) _).trans a.symm
  have aff : IsAffineOpen U.val := U.property
  have eq : g ≫ Spec.map q = B.subschemeι ≫ (f ∣_ U.val) ≫ aff.isoSpec.hom := by
    apply AlgebraicGeometry.ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      aff.isoSpec_hom_appTop, Category.assoc, Category.assoc,
      ← Category.assoc U.val.topIso.inv, ← chart]
    rw [← cancel_epi (Scheme.ΓSpecIso Γ(Y, U.val)).inv, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Iso.inv_hom_id_assoc, Category.assoc]
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (baseRingToGlobalSections_apply
      (Γ(Y, U.val) ⧸ I) B.subscheme _).symm.trans (fac a))
  have : IsProper (g ≫ Spec.map q) := by rw [eq]; infer_instance
  exact IsProper.of_comp g (Spec.map q)

private theorem divisor_dimension [IsIntegral X] [IsNoetherian X]
    (dim : topologicalKrullDim X ≤ 2) {B : X.IdealSheafData} (b : B.IsEffectiveCartier) :
    topologicalKrullDim B.subscheme ≤ 1 := by
  have := b.isSchemeTheoreticallyDominant_support_compl_ι
  let D : X.Opens := B.support.compl
  obtain ⟨x⟩ := (IsDominant.denseRange (f := D.ι)).nonempty
  have nd : ¬ DenseRange B.subschemeι := by
    intro d
    have mem := d (D.ι x)
    rw [B.subschemeι.isClosedEmbedding.isClosed_range.closure_eq, B.range_subschemeι] at mem
    exact x.property mem
  have le := (B.subschemeι.isClosedEmbedding.isInducing.topologicalKrullDim_add_one_le nd).trans dim
  exact ENat.WithBot.add_le_add_natCast_right_iff (c := 1).mp (by norm_num; exact le)

theorem dimension_one_of_positive_degree (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] (dim : topologicalKrullDim X ≤ 1)
    (L : InvertibleSheaf X) (pos : 0 < InvertibleSheaf.eulerDegree K L) :
    topologicalKrullDim X = 1 := by
  by_contra ne
  have zero : topologicalKrullDim X ≤ 0 := by
    have nm : ¬ IsMax (0 : WithBot ℕ∞) :=
      not_isMax_of_lt (show (0 : WithBot ℕ∞) < 1 by norm_num)
    exact (Order.lt_succ_iff_of_not_isMax nm).mp (lt_of_le_of_ne dim ne)
  have := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have : IsLocallyArtinian X := .of_topologicalKrullDim_le_zero zero
  have : IsArtinianScheme X := ⟨⟩
  have := LocallyQuasiFinite.of_finite_preimage_singleton (X ↘ Spec (.of K))
    fun _ ↦ Set.toFinite _
  have := IsFinite.of_locallyQuasiFinite (X ↘ Spec (.of K))
  obtain ⟨e⟩ := Modification.trivial_on_finite K L
  have eq := InvertibleSheaf.eulerDegree_congr K (L := L) (M := InvertibleSheaf.trivial X)
    (e ≪≫ (InvertibleSheaf.trivialObjIsoUnit X).symm)
  simp [eq] at pos

/-- The exceptional line is measured over the residue field presented by the affine
neighbourhood. Its degree is one precisely at a regular point. -/
theorem RationalModel.exceptional_degree {k : Type u} [Field k] {base : Y ⟶ Spec (.of k)}
    (h : RationalModel base) (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let I := J.ideal U
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let b : B.IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase.comap V.ι
    let L := (InvertibleSheaf.pullback B.subschemeι).obj b.toInvertibleSheaf
    let _ : I.IsMaximal := point_maximal y cl U hy
    let _ := Ideal.Quotient.field I
    ∃ _ : B.subscheme.Over (Spec (.of (Γ(Y, U.val) ⧸ I))),
      (∀ a, baseRingToGlobalSections (Γ(Y, U.val) ⧸ I) B.subscheme (Ideal.Quotient.mk I a) =
        topRestriction B.subschemeι (chartMap f U a)) ∧
      IsProper (B.subscheme ↘ Spec (.of (Γ(Y, U.val) ⧸ I))) ∧
      topologicalKrullDim B.subscheme = 1 ∧
      let d := InvertibleSheaf.eulerDegree (Γ(Y, U.val) ⧸ I) L
      d = (embeddingDim y : ℤ) - 1 ∧ 1 ≤ d ∧
      (d = 1 ↔ IsRegularLocalRing (Y.presheaf.stalk y)) ∧
      (¬ IsRegularLocalRing (Y.presheaf.stalk y) → 2 ≤ d) := by
  intro J I f V B b L mx fieldI
  let _ : Y.Over (Spec (.of k)) := ⟨base⟩
  have := h.integral
  have : IsProper (Y ↘ Spec (.of k)) := h.proper
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have nz := point_center_nonzero (k := k) h.dim y cl
  obtain ⟨m, z⟩ := h.point y cl
  let φ := (topRestriction B.subschemeι).hom.comp (chartMap f U).hom
  have ker : I ≤ RingHom.ker φ := by
    intro a ha
    have mem : chartMap f U a ∈ B.sections ⊤ :=
      (contracted_mem f U (J.comap f) a).mp (J.le_map_comap f U ha)
    exact B.mem_sections_iff.mp mem
  obtain ⟨over, fac⟩ := quotient_base I φ ker
  have prop := proper_over_point f U B I fac
  have upper : topologicalKrullDim B.subscheme ≤ 1 := by
    have := z.integral
    have := z.proper
    have := isNoetherian_of_finiteType (f ≫ base)
    have : IsNoetherian V.toScheme := isNoetherian_of_finiteType V.ι
    obtain ⟨_, hu, x, rfl⟩ := (IsDominant.denseRange (f := f)).inter_open_nonempty
      U.val U.val.isOpen ⟨y, hy⟩
    have : Nonempty V := ⟨⟨x, hu⟩⟩
    exact divisor_dimension ((topologicalKrullDim_subspace_le _ V).trans z.dim.le) b
  have eq := exceptional_euler I b φ fac (h.point_sections y cl U)
    (h.exceptional_one (Y.fromSpecResidueField y) nz U)
  have dim : Module.finrank (Γ(Y, U.val) ⧸ I) I.Cotangent = embeddingDim y :=
    point_cotangent_dimension y cl U hy
  rw [dim] at eq
  obtain ⟨lower, reg⟩ := h.embedding_bounds y cl
  refine ⟨over, fac, prop, dimension_one_of_positive_degree (Γ(Y, U.val) ⧸ I) upper L ?_, ?_⟩
  · rw [eq]
    omega
  intro d
  have result : d = (embeddingDim y : ℤ) - 1 := eq
  rw [← reg]
  omega

end Surfaces.Eff
