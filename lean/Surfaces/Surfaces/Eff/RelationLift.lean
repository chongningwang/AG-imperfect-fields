/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalGenerators
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits

/-! # Lifting sections using relations computed on a basis -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Eff

universe u

variable {X : Scheme.{u}} {A B C : X.Modules} {ι : Type u} [Fintype ι]

theorem app_sum_apply (f : ι → (A ⟶ B)) (U : X.Opens) (a : Γ(A, U)) :
    (∑ i, f i).app U a = ∑ i, (f i).app U a := by
  let h : (A ⟶ B) →+ Γ(B, U) :=
    { toFun := fun g ↦ g.app U a
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact map_sum h f Finset.univ

theorem desc_apply [HasBiproduct (fun _ : ι ↦ A)] (f : ι → (A ⟶ B)) (U : X.Opens)
    (t : Γ(⨁ fun _ : ι ↦ A, U)) :
    (biproduct.desc f).app U t =
      ∑ i, (f i).app U ((biproduct.π (fun _ : ι ↦ A) i).app U t) := by
  have eq : biproduct.desc f =
      ∑ i, biproduct.π (fun _ : ι ↦ A) i ≫ f i := by
    rw [← Category.id_comp (biproduct.desc f), ← biproduct.total, Preadditive.sum_comp]
    simp only [Category.assoc, biproduct.ι_desc]
  rw [eq, app_sum_apply]
  rfl

theorem desc_hit [HasBiproduct (fun _ : ι ↦ A)] (f : ι → (A ⟶ B)) (U : X.Opens)
    (a : ι → Γ(A, U)) :
    (biproduct.desc f).app U (∑ i, (biproduct.ι (fun _ : ι ↦ A) i).app U (a i)) =
      ∑ i, (f i).app U (a i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, biproduct.ι_desc]

theorem biproduct_qc (A : X.Modules) [A.IsQuasicoherent] (ι : Type u)
    [HasBiproduct (fun _ : ι ↦ A)] :
    (⨁ fun _ : ι ↦ A).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (biproduct.isoCoproduct (fun _ : ι ↦ A)).symm (isQuasicoherent_sigma _)

theorem relation_lift {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] [A.IsQuasicoherent] [B.IsQuasicoherent] [C.IsQuasicoherent]
    (van : Subsingleton (Cohomology A 1))
    (cd : ∀ P : X.Modules, P.IsQuasicoherent → Subsingleton (Cohomology P 2))
    (g : B ⟶ C) [Epi g] (r : ι → (A ⟶ B)) (z : ∀ i, r i ≫ g = 0)
    {α : Type*} {V : α → X.Opens} (basis : TopologicalSpace.Opens.IsBasis (Set.range V))
    (span : ∀ j (b : Γ(B, V j)), g.app (V j) b = 0 →
      ∃ a : ι → Γ(A, V j), ∑ i, (r i).app (V j) (a i) = b) :
    Function.Surjective ⇑(g.app ⊤) := by
  have : HasBiproduct (fun _ : ι ↦ A) := HasBiproduct.of_hasCoproduct _
  have := biproduct_qc A ι
  let q := biproduct.desc r
  have eq : q ≫ g = 0 := by
    apply biproduct.hom_ext'
    intro i
    unfold q
    rw [← Category.assoc, biproduct.ι_desc, z, comp_zero]
  let p := kernel.lift g q eq
  have ep : Epi p := by
    apply Hom.epi_of_surjective_app_of_isBasis _ basis
    intro j t
    have h : g.app (V j) ((kernel.ι g).app (V j) t) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition]
      rfl
    obtain ⟨a, ha⟩ := span j _ h
    refine ⟨∑ i, (biproduct.ι (fun _ : ι ↦ A) i).app (V j) (a i), ?_⟩
    apply (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor (V j)).map_mono (kernel.ι g))
    rw [sectionsFunctor_map_hom_apply, sectionsFunctor_map_hom_apply,
      ← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.lift_ι]
    exact (desc_hit r _ a).trans ha
  have vp : Subsingleton (Cohomology (⨁ fun _ : ι ↦ A) 1) :=
    (cohomologyBiproductLinearEquiv k (fun _ : ι ↦ A) 1).toEquiv.subsingleton
  have ex : (ShortComplex.kernelSequence p).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  have eg : (ShortComplex.kernelSequence g).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  exact sections_surjective eg (@Function.Surjective.subsingleton _ _ _ vp
    (cohomologyMap_surjective ex 1 2 rfl (cd (kernel p) inferInstance)))

/-- A local description of all relations by antisymmetric pairs suffices for
surjectivity on global sections if the coefficient sheaf has vanishing H¹. -/
theorem pair_lift {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] [A.IsQuasicoherent] [B.IsQuasicoherent] [C.IsQuasicoherent]
    (van : Subsingleton (Cohomology A 1))
    (cd : ∀ P : X.Modules, P.IsQuasicoherent → Subsingleton (Cohomology P 2))
    (m : ι → (A ⟶ B)) (f : ι → (B ⟶ C)) (comm : ∀ i j, m j ≫ f i = m i ≫ f j)
    {α : Type*} {V : α → X.Opens} (basis : TopologicalSpace.Opens.IsBasis (Set.range V))
    (sur : ∀ t (c : Γ(C, V t)), ∃ b : ι → Γ(B, V t), ∑ i, (f i).app (V t) (b i) = c)
    (span : ∀ t (b : ι → Γ(B, V t)), ∑ i, (f i).app (V t) (b i) = 0 →
      ∃ a : ι → ι → Γ(A, V t), ∀ i, ∑ j, (m j).app (V t) (a i j - a j i) = b i)
    (c : Γ(C, ⊤)) : ∃ b : ι → Γ(B, ⊤), ∑ i, (f i).app ⊤ (b i) = c := by
  have : HasBiproduct (fun _ : ι ↦ B) := HasBiproduct.of_hasCoproduct _
  have := biproduct_qc B ι
  let g := biproduct.desc f
  let d := biproduct.ι (fun _ : ι ↦ B)
  let r : ι × ι → (A ⟶ ⨁ fun _ : ι ↦ B) := fun (i, j) ↦ m j ≫ d i - m i ≫ d j
  have z : ∀ ij, r ij ≫ g = 0 := by
    rintro ⟨i, j⟩
    simp only [r, g, d, Preadditive.sub_comp, Category.assoc, biproduct.ι_desc, comm i j, sub_self]
  have : Epi g := by
    apply Hom.epi_of_surjective_app_of_isBasis _ basis
    intro t y
    obtain ⟨b, hb⟩ := sur t y
    exact ⟨_, (desc_hit f _ b).trans hb⟩
  suffices Function.Surjective ⇑(g.app ⊤) by
    obtain ⟨b, hb⟩ := this c
    exact ⟨_, (desc_apply f _ b).symm.trans hb⟩
  apply relation_lift (k := k) van cd g r z basis
  intro t y hy
  let b := fun i ↦ (biproduct.π (fun _ : ι ↦ B) i).app (V t) y
  obtain ⟨a, ha⟩ := span t b ((desc_apply f _ y).symm.trans hy)
  refine ⟨fun ij ↦ a ij.1 ij.2, ?_⟩
  have total : ∑ i, (d i).app (V t) (b i) = y := by
    unfold b d
    simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, ← app_sum_apply, biproduct.total]
    rfl
  rw [Fintype.sum_prod_type]
  change ∑ i, ∑ j, ((d i).app (V t) ((m j).app (V t) (a i j)) -
    (d j).app (V t) ((m i).app (V t) (a i j))) = y
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ (d j).app (V t) ((m i).app (V t) (a i j))),
    ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ total
  apply Finset.sum_congr rfl
  intro i _
  rw [← ha i]
  simp only [map_sum, map_sub, Finset.sum_sub_distrib]

end Surfaces.Eff
