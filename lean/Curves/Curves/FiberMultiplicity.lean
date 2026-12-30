/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.FiberAlgebra
public import Curves.GeometricFiber
public import Curves.LocalPushout

/-! # The inseparable residue degree as a lower bound for a geometric fiber length -/

@[expose] public section
noncomputable section

open Module IsLocalRing CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification

universe u

namespace Curves.ConstantExtension

def fiberLength {A R : CommRingCat.{u}} [IsLocalRing A] (r : A ⟶ R) :=
  length R (R ⧸ (maximalIdeal A).map r.hom)

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  {W U : Scheme.{u}} [W.Over (Spec (.of k))] [U.Over (Spec (.of L))]
  (b : U ⟶ W) (sq : IsPullback b (U ↘ Spec (.of L)) (W ↘ Spec (.of k)) (Spec.algebraMap k L))
  (w : W) {T : Type u} [CommRing T] [Algebra L T] (i : W.residueField w →+* T)

include sq in
theorem lift_fiber
    (hi : i.comp (algebraMap k (W.residueField w)) = (algebraMap L T).comp (algebraMap k L)) :
    ∃ s : Spec (.of T) ⟶ U, s ≫ b = Spec.map (CommRingCat.ofHom i) ≫ W.fromSpecResidueField w ∧
      s ≫ (U ↘ Spec (.of L)) = Spec.map (CommRingCat.ofHom (algebraMap L T)) := by
  let f := Spec.map (CommRingCat.ofHom i) ≫ W.fromSpecResidueField w
  let g := Spec.map (CommRingCat.ofHom (algebraMap L T))
  have he : f ≫ (W ↘ Spec (.of k)) = g ≫ Spec.algebraMap k L := by
    unfold f g
    rw [Category.assoc, Scheme.fromSpecResidueField_comp_over, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hi)
  exact ⟨sq.lift f g he, sq.lift_fst .., sq.lift_snd ..⟩

variable [IsLocalRing T] (s : Spec (.of T) ⟶ U)
  (hs : s ≫ (U ↘ Spec (.of L)) = Spec.map (CommRingCat.ofHom (algebraMap L T)))

include hs in
theorem lift_closed [IsAlgClosed L] [U.IsCurveOver L]
    (j : T →ₐ[L] L) [IsLocalHom j.toRingHom] :
    s (closedPoint T) ∈ closedPoints U := by
  let f := Spec.map (CommRingCat.ofHom j.toRingHom) ≫ s
  have he : f ≫ (U ↘ Spec (.of L)) = 𝟙 _ := by
    unfold f
    rw [Category.assoc, hs, ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext j.commutes))
  have h : f (closedPoint L) ∈ closedPoints U :=
    (pointEquivClosedPoint (U ↘ Spec (.of L)) ⟨f, he⟩).property
  unfold f at h
  erw [Scheme.Hom.comp_apply, Spec_closedPoint] at h
  exact h

include hs in
theorem lift_stalk {x : U} (hx : s (closedPoint T) = x) :
    ∃ g : U.presheaf.stalk x →ₐ[L] T,
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ U.fromSpecStalk x = s := by
  obtain ⟨g, hg⟩ := factor_stalk s hx
  have he := hs
  rw [← hg, Category.assoc, Scheme.fromSpecStalk_comp_over, ← Spec.map_comp] at he
  have hc := Spec.map_injective he
  exact ⟨{ g.hom with commutes' := fun a ↦ ConcreteCategory.congr_hom hc a }, hg⟩

include sq in
theorem exists_large_fiber [IsAlgClosed L] [U.IsCurveOver L]
    [FiniteDimensional k (W.residueField w)] :
    ∃ x : closedPoints U, b x.val = w ∧
      ∀ r : W.presheaf.stalk w ⟶ U.presheaf.stalk x.val,
        Spec.map r ≫ W.fromSpecStalk w = U.fromSpecStalk x.val ≫ b →
        (Field.finInsepDegree k (W.residueField w) : ℕ∞) ≤ fiberLength r := by
  obtain ⟨T, _, _, _, _, i, hi, hspan, hdim, j, hj⟩ :=
    exists_fiber_algebra (W.residueField w) L k
  obtain ⟨s, hf, hs⟩ := lift_fiber k L b sq w i hi
  let x : closedPoints U := ⟨_, lift_closed L s hs j⟩
  refine ⟨x, ?_, fun r hr ↦ ?_⟩
  · change (s ≫ b) (closedPoint T) = w
    rw [hf]
    erw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  obtain ⟨g, hg⟩ := lift_stalk L s hs (show s (closedPoint T) = x.val from rfl)
  have he : r ≫ CommRingCat.ofHom g.toRingHom = W.residue w ≫ CommRingCat.ofHom i := by
    apply stalk_ext
    erw [Spec.map_comp, Category.assoc, hr, ← Category.assoc, hg, hf,
      Spec.map_comp, Category.assoc]
    rfl
  have h (a : W.presheaf.stalk w) : g (r a) = i (W.residue w a) :=
    ConcreteCategory.congr_hom he a
  have : FiniteDimensional L (ResidueField (U.presheaf.stalk x.val)) := finite_residueField L x
  rw [← hdim]
  apply fiber_length_le L g (surjective_of_fiber_span _ L i g hspan (fun a ↦ by
    obtain ⟨z, rfl⟩ := W.residue_surjective w a
    exact ⟨_, h z⟩))
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change g (r a) = 0
  rw [h, show W.residue w a = 0 from (residue_eq_zero_iff _).mpr ha, map_zero]

end Curves.ConstantExtension
