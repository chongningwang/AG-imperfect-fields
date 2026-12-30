/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ParameterPushout

/-! # Image of the parameter field under the power map -/

@[expose] public section
noncomputable section

open CategoryTheory IntermediateField Module
open scoped TensorProduct IntermediateField

universe u

namespace Curves.GenericLength

theorem parameter_equiv {R F : Type*} [Field R] [Field F] (k : Type*) [Field k]
    [Algebra k F] (z : F) (m : R →+* F) (hr : ∀ x, m x ∈ k⟮z⟯)
    (hz : ∃ x, m x = z) (hc : ∀ c, ∃ x, m x = algebraMap k F c) :
    ∃ a : R ≃+* k⟮z⟯, ∀ x, (a x : F) = m x := by
  let f : R →+* k⟮z⟯ := m.codRestrict _ hr
  have h : Function.Surjective f := by
    intro y
    suffices ∃ x, m x = (y : F) by
      obtain ⟨x, hx⟩ := this
      exact ⟨x, Subtype.ext hx⟩
    refine adjoin_induction k (motive := fun y _ ↦ ∃ x, m x = y) ?_ hc ?_ ?_ ?_ y.property
    · rintro _ rfl
      exact hz
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨_, map_add m x y⟩
    · rintro _ _ ⟨x, rfl⟩
      exact ⟨_, map_inv₀ m x⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨_, map_mul m x y⟩
  exact ⟨RingEquiv.ofBijective f ⟨f.injective, h⟩, fun _ ↦ rfl⟩

variable (k K : Type u) [Field k] [Field K] [Algebra k K] {F : Type u} [Field F] [Algebra k F]
  (t : F) {A : CommRingCat.{u}} (i : CommRingCat.of F ⟶ A) (b : CommRingCat.of K ⟶ A)
  (sq : IsPushout (CommRingCat.ofHom (algebraMap k F)) (CommRingCat.ofHom (algebraMap k K)) i b)
  (g : A →+* F) (σ : K ≃+* k) {p e : ℕ}
  (hi : ∀ x : F, g (i x) = x ^ p ^ e) (hb : ∀ c : K, g (b c) = algebraMap k F (σ c))

include hi hb

theorem parameter_apply (x : k⟮t⟯) (c : K) :
    g (parameterMap k K t i b sq (x ⊗ₜ[k] c)) = (x : F) ^ p ^ e * algebraMap k F (σ c) := by
  have hl : parameterMap k K t i b sq (x ⊗ₜ[k] (1 : K)) = i (x : F) :=
    ConcreteCategory.congr_hom (parameter_left k K t i b sq) x
  have hr : parameterMap k K t i b sq ((1 : k⟮t⟯) ⊗ₜ[k] c) = b c :=
    ConcreteCategory.congr_hom (parameter_right k K t i b sq) c
  rw [← hi, ← hb, ← hl, ← hr, ← map_mul, ← map_mul]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem parameter_mem [ExpChar F p] (l : k⟮t⟯ ⊗[k] K) :
    g (parameterMap k K t i b sq l) ∈ k⟮t ^ p ^ e⟯ := by
  induction l using TensorProduct.inductionOn with
  | tmul x c =>
    rw [parameter_apply k K t i b sq g σ hi hb]
    exact mul_mem (power_mem_parameter k e x) (IntermediateField.algebraMap_mem _ _)
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

theorem parameter_generators :
    let m := g.comp (parameterMap k K t i b sq).hom
    (∃ x, m x = t ^ p ^ e) ∧ ∀ c, ∃ x, m x = algebraMap k F c := by
  have h := parameter_apply k K t i b sq g σ hi hb
  constructor
  · let x : k⟮t⟯ := ⟨t, mem_adjoin_simple_self _ _⟩
    exact ⟨x ⊗ₜ[k] 1, (h x 1).trans (by simp [x])⟩
  · intro c
    exact ⟨1 ⊗ₜ[k] σ.symm c, (h 1 (σ.symm c)).trans (by simp)⟩

theorem parameter_degree [ExpChar F p] (ht : Transcendental k t)
    (hf : IsField (k⟮t⟯ ⊗[k] K)) :
    @finrank (k⟮t⟯ ⊗[k] K) F _ _ (g.comp (parameterMap k K t i b sq).hom).toAlgebra.toModule =
      p ^ e * finrank k⟮t⟯ F := by
  let _ : Field (k⟮t⟯ ⊗[k] K) := IsField.toField hf
  let m := g.comp (parameterMap k K t i b sq).hom
  let _ := m.toAlgebra
  obtain ⟨hz, hc⟩ := parameter_generators k K t i b sq g σ hi hb
  obtain ⟨a, ha⟩ := parameter_equiv k (t ^ p ^ e) m
    (parameter_mem k K t i b sq g σ hi hb) hz hc
  exact (Algebra.finrank_eq_of_equiv_equiv a (RingEquiv.refl F) (RingHom.ext ha)).trans
    (power_degree k ht _)

end Curves.GenericLength
