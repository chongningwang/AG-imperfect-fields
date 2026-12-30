/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ReductionLift
public import Curves.ConstantCohomology
public import Curves.LineRegular
public import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-! # Reduction of the line after a purely inseparable change of constants -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.ConstantExtension

variable (k F : Type u) [Field k] [Field F] [Algebra k F]

/-- Regard the projective line over F as a scheme over k. -/
abbrev lineOver : (projectiveLine F).Over (Spec (.of k)) :=
  ⟨(projectiveLine F ↘ Spec (.of F)) ≫ Spec.algebraMap k F⟩

theorem spec_ext [IsPurelyInseparable k F] {Z : Scheme.{u}} [IsIntegral Z]
    {f g : Z ⟶ Spec (.of F)} (h : f ≫ Spec.algebraMap k F = g ≫ Spec.algebraMap k F)
    (p : ℕ) [CharP k p] [Fact p.Prime] : f = g := by
  let i := Z.fromSpecStalk (genericPoint Z)
  apply ext_of_isDominant_of_isSeparated (Spec.algebraMap k F) h i
  let a := Spec.preimage (i ≫ f)
  let b := Spec.preimage (i ≫ g)
  have he : CommRingCat.ofHom (algebraMap k F) ≫ a = CommRingCat.ofHom (algebraMap k F) ≫ b := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
      Category.assoc]
    exact congrArg (i ≫ ·) h
  suffices a = b by
    rw [← Spec.map_preimage (i ≫ f), ← Spec.map_preimage (i ≫ g)]
    exact congrArg Spec.map this
  have := charP_of_injective_algebraMap (algebraMap k F).injective p
  have := charP_of_injective_ringHom a.hom.injective p
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem k p x
  apply iterateFrobenius_inj _ p n
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← hy]
  exact congrArg (fun l ↦ l.hom y) he

attribute [local instance low] lineOver
attribute [local instance] over

theorem reducedLine (K : Type u) [Field K] [Algebra k K] [IsPurelyInseparable k F]
    (r : F →+* K) (hr : ∀ x, r (algebraMap k F x) = algebraMap k K x)
    (p : ℕ) [CharP k p] [Fact p.Prime]
    [IsIntegral (base k K (projectiveLine F)).nilradical.subscheme] :
    ∃ i : (base k K (projectiveLine F)).nilradical.subscheme ≅ projectiveLine K,
      i.hom.IsOver (Spec (.of K)) := by
  let T := base k K (projectiveLine F)
  let j := T.nilradical.subschemeι
  let f := projectiveLine.baseChangeProjection k F
  let g := projectiveLine.baseChangeProjection k K
  let a := projectiveLine F ↘ Spec (.of F)
  let b := projectiveLine K ↘ Spec (.of K)
  let l := projection k K (projectiveLine F)
  let t := T ↘ Spec (.of K)
  let s := Spec.map (CommRingCat.ofHom r)
  have hf := projectiveLine.isPullback_baseChangeProjection k F
  have hg := projectiveLine.isPullback_baseChangeProjection k K
  have ht := square k K (projectiveLine F)
  have hs : s ≫ Spec.algebraMap k F = Spec.algebraMap k K := by
    unfold s Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hr))
  have hw : g ≫ (projectiveLine k ↘ Spec (.of k)) = (b ≫ s) ≫ Spec.algebraMap k F := by
    rw [Category.assoc, hs]
    exact hg.w
  let u := hf.lift g (b ≫ s) hw
  have hu : u ≫ f = g := hf.lift_fst _ _ _
  have hv : u ≫ a = b ≫ s := hf.lift_snd _ _ _
  have hw' : u ≫ (projectiveLine F ↘ Spec (.of k)) = b ≫ Spec.algebraMap k K := by
    change u ≫ a ≫ Spec.algebraMap k F = _
    rw [← Category.assoc, hv, Category.assoc, hs]
  let v := ht.lift u b hw'
  have vl : v ≫ l = u := ht.lift_fst _ _ _
  have vt : v ≫ t = b := ht.lift_snd _ _ _
  have hl : l ≫ a ≫ Spec.algebraMap k F = t ≫ Spec.algebraMap k K := ht.w
  have hx : (l ≫ f) ≫ (projectiveLine k ↘ Spec (.of k)) = t ≫ Spec.algebraMap k K := by
    rw [Category.assoc, show f ≫ _ = a ≫ Spec.algebraMap k F from hf.w]
    exact hl
  let w := hg.lift (l ≫ f) t hx
  have wg : w ≫ g = l ≫ f := hg.lift_fst _ _ _
  have wb : w ≫ b = t := hg.lift_snd _ _ _
  have hvj : Cover.reductionLift v ≫ j = v := Cover.reductionLift_comp v
  refine ⟨⟨j ≫ w, Cover.reductionLift v, ?_, ?_⟩, ?_⟩
  · apply (cancel_mono j).mp
    rw [Category.assoc, hvj, Category.id_comp]
    apply ht.hom_ext
    · change ((j ≫ w) ≫ v) ≫ l = j ≫ l
      rw [Category.assoc, vl]
      apply hf.hom_ext
      · change ((j ≫ w) ≫ u) ≫ f = (j ≫ l) ≫ f
        rw [Category.assoc, hu, Category.assoc, wg, Category.assoc]
      · change ((j ≫ w) ≫ u) ≫ a = (j ≫ l) ≫ a
        apply spec_ext k F _ p
        simp only [Category.assoc, hl, reassoc_of% hv, hs, reassoc_of% wb]
    · change ((j ≫ w) ≫ v) ≫ t = j ≫ t
      rw [Category.assoc, vt, Category.assoc, wb]
  · rw [← Category.assoc, hvj]
    apply hg.hom_ext
    · change (v ≫ w) ≫ g = 𝟙 _ ≫ g
      rw [Category.assoc, wg, ← Category.assoc, vl, hu, Category.id_comp]
    · change (v ≫ w) ≫ b = 𝟙 _ ≫ b
      rw [Category.assoc, wb, vt, Category.id_comp]
  · constructor
    change (j ≫ w) ≫ b = j ≫ t
    rw [Category.assoc, wb]

variable (p e : ℕ) [Fact p.Prime] [CharP k p]

theorem factor_power [FiniteDimensional k F] [IsPurelyInseparable k F]
    (hd : finrank k F ≤ p ^ e) :
    ∃ r : F →+* k, ∀ x, r (algebraMap k F x) = iterateFrobenius k p e x := by
  have := charP_of_injective_algebraMap (algebraMap k F).injective p
  let i := (algebraMap k F).rangeRestrictFieldEquiv
  let g := (iterateFrobenius F p e).codRestrict (algebraMap k F).fieldRange
    (fun x ↦ TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow k F p hd x)
  refine ⟨i.symm.toRingHom.comp g, fun x ↦ ?_⟩
  apply i.injective
  change i (i.symm _) = _
  rw [i.apply_symm_apply]
  apply Subtype.ext
  exact (map_pow (algebraMap k F) x (p ^ e)).symm

end Curves.ConstantExtension
