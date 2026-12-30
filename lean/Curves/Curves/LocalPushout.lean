/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerPushout
public import Mathlib.Algebra.Category.Ring.Constructions

/-! # A local criterion for a pushout of stalks -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory

universe u

namespace Curves.Modification

open IsLocalRing

theorem pushout_of_local {A B R S : CommRingCat.{u}} [IsLocalRing S]
    (f : A ⟶ B) (a : A ⟶ R) (b : B ⟶ S) (g : R ⟶ S) [IsLocalHom g.hom]
    (h : f ≫ b = a ≫ g) (k : Type u) [Field k] [Algebra k R]
    {p e : ℕ} [ExpChar k p] (hp : HasPowers (p ^ e) f.hom)
    (lift : ∀ {T : CommRingCat.{u}} [IsLocalRing T] (i : B ⟶ T) (j : R ⟶ T)
      [IsLocalHom j.hom], f ≫ i = a ≫ j → ∃ l : S ⟶ T, b ≫ l = i ∧ g ≫ l = j)
    (ext : ∀ l : S ⟶ S, b ≫ l = b → g ≫ l = g → l = 𝟙 _) :
    IsPushout f a b g := by
  let d := pushout.desc b g h
  have hd : pushout.inr f a ≫ d = g := pushout.inr_desc ..
  have hb : pushout.inl f a ≫ d = b := pushout.inl_desc ..
  have : IsLocalHom (pushout.inr f a ≫ d).hom := by rw [hd]; infer_instance
  obtain ⟨ht, hj, _⟩ := HasPowers.local_pushout (IsPushout.of_hasPushout f a) k hp d
  obtain ⟨l, hl, hr⟩ := lift _ _ (pushout.condition (f := f) (g := a))
  have h₁ : l ≫ d = 𝟙 _ := ext _ (by rw [← Category.assoc, hl, hb])
    (by rw [← Category.assoc, hr, hd])
  have h₂ : d ≫ l = 𝟙 _ := by
    apply pushout.hom_ext
    · rw [← Category.assoc, hb, hl, Category.comp_id]
    · rw [← Category.assoc, hd, hr, Category.comp_id]
  exact IsPushout.of_iso_pushout ⟨h⟩ ⟨l, d, h₁, h₂⟩ hl hr

variable {V W V' W' : Scheme.{u}} {f : V ⟶ W} {g : V' ⟶ W'} {a : V' ⟶ V} {b : W' ⟶ W}
  (h : IsPullback g a b f) (x : V')

theorem stalk_transport (y : W') (w : W) (hw : b y = w) :
    Spec.map (eqToHom (congrArg W.presheaf.stalk hw.symm) ≫ b.stalkMap y) ≫
      W.fromSpecStalk w =
      W'.fromSpecStalk y ≫ b := by
  subst w
  simp

include h in
theorem stalk_end (l : V'.presheaf.stalk x ⟶ V'.presheaf.stalk x)
    (ha : a.stalkMap x ≫ l = a.stalkMap x) (hg : g.stalkMap x ≫ l = g.stalkMap x) :
    l = 𝟙 _ := by
  apply stalk_ext
  rw [Spec.map_id, Category.id_comp]
  apply h.hom_ext
  · rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, hg]
  · rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, ha]

variable (r : W.presheaf.stalk (f (a x)) ⟶ W'.presheaf.stalk (g x))
  (hr : Spec.map r ≫ W.fromSpecStalk (f (a x)) = W'.fromSpecStalk (g x) ≫ b)

include h hr in
theorem stalk_lift (hi : Function.Injective g) {T : CommRingCat.{u}} [IsLocalRing T]
    (i : V.presheaf.stalk (a x) ⟶ T) (j : W'.presheaf.stalk (g x) ⟶ T) [IsLocalHom j.hom]
    (he : f.stalkMap (a x) ≫ i = r ≫ j) :
    ∃ l : V'.presheaf.stalk x ⟶ T, a.stalkMap x ≫ l = i ∧ g.stalkMap x ≫ l = j := by
  let u := Spec.map j ≫ W'.fromSpecStalk (g x)
  let v := Spec.map i ≫ V.fromSpecStalk (a x)
  have hw : u ≫ b = v ≫ f := by
    unfold u v
    rw [Category.assoc, ← hr, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, he]
  let z := h.lift u v hw
  have hz : z ≫ g = u := h.lift_fst ..
  have hx : z (closedPoint T) = x := by
    apply hi
    erw [← Scheme.Hom.comp_apply, hz]
    change W'.fromSpecStalk (g x) (Spec.map j (closedPoint T)) = g x
    erw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨l, hl⟩ := factor_stalk z hx
  refine ⟨l, stalk_ext ?_, stalk_ext ?_⟩
  · rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, hl]
    exact h.lift_snd ..
  · rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, hl, hz]

include h hr in
theorem stalk_pushout (hi : Function.Injective g)
    (k : Type u) [Field k] [Algebra k (W'.presheaf.stalk (g x))]
    {p e : ℕ} [ExpChar k p] (hp : HasPowers (p ^ e) (f.stalkMap (a x)).hom) :
    IsPushout (f.stalkMap (a x)) r (a.stalkMap x) (g.stalkMap x) := by
  refine pushout_of_local _ _ _ _ ?_ k hp (stalk_lift h x r hr hi) (stalk_end h x)
  apply stalk_ext
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hr,
    Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Category.assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk,
    Category.assoc, Category.assoc, h.w]

end Curves.Modification
