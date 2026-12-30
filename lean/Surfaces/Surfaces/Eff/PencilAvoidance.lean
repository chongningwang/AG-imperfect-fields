/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExceptionalSequence
public import Mathlib.Algebra.Module.Submodule.Union

/-! # A pencil in the given line bundle over an infinite field -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Eff

universe u

namespace Pencil

variable {X Z : Scheme.{u}} (L : InvertibleSheaf X) {U : X.Opens}

private theorem bad_add (x : X) (hx : x ∈ U)
    (gen : ∃ e : Γ(L.obj, U), x ∈ L.obj.nonvanishingLocus e)
    (a b : Γ(L.obj, U)) (ha : x ∉ L.obj.nonvanishingLocus a)
    (hb : x ∉ L.obj.nonvanishingLocus b) : x ∉ L.obj.nonvanishingLocus (a + b) := by
  obtain ⟨e, he⟩ := gen
  rw [mem_nonvanishingLocus_iff_of_mem hx] at he ha hb ⊢
  let g := L.obj.presheaf.germ U x hx
  obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp he (g a)
  obtain ⟨s, hs⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp he (g b)
  have nr : r ∈ nonunits (X.presheaf.stalk x) :=
    fun h ↦ ha (hr ▸ (span_smul_eq_top_iff L.obj x).mpr ⟨h, he⟩)
  have ns : s ∈ nonunits (X.presheaf.stalk x) :=
    fun h ↦ hb (hs ▸ (span_smul_eq_top_iff L.obj x).mpr ⟨h, he⟩)
  change ¬ Submodule.span (X.presheaf.stalk x) {g (a + b)} = ⊤
  rw [map_add, ← hr, ← hs, ← add_smul, span_smul_eq_top_iff]
  exact fun h ↦ IsLocalRing.nonunits_add nr ns h.1

variable (k : Type u) [Field k] [Infinite k] [X.Over (Spec (.of k))]

include k in
theorem avoid {ι : Type*} [Finite ι] (p : ι → X)
    (gen : ∀ i, ∃ e : Γ(L.obj, U), p i ∈ L.obj.nonvanishingLocus e) :
    ∃ s : Γ(L.obj, U), ∀ i, p i ∈ L.obj.nonvanishingLocus s := by
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (.op U)).hom.toAlgebra
  let _ := sectionsBaseModule k L.obj U
  let bad (i : ι) : Submodule k Γ(L.obj, U) :=
    { carrier := {s | p i ∉ L.obj.nonvanishingLocus s}
      zero_mem' := by simp [nonvanishingLocus_zero]
      add_mem' := by
        obtain ⟨s, hs⟩ := gen i
        exact fun {a b} ↦ bad_add L _ (L.obj.nonvanishingLocus_le s hs) (gen i) a b
      smul_mem' := by
        intro r s hs
        change p i ∉ L.obj.nonvanishingLocus ((algebraMap k Γ(X, U) r) • s)
        rw [nonvanishingLocus_smul]
        exact fun h ↦ hs h.2 }
  obtain ⟨s, hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad (by
    intro i eq
    obtain ⟨a, ha⟩ := gen i
    have h : a ∈ bad i := eq.symm ▸ Submodule.mem_top
    exact h ha)
  exact ⟨s, fun i ↦ by_contra (hs i)⟩

variable [IsNoetherian Z] (f : Z ⟶ X)
    (gen : ∀ z : Z, ∃ e : Γ(L.obj, U), f z ∈ L.obj.nonvanishingLocus e)

include k gen in
theorem cut (V : Z.Opens) (n : ℕ∞) (bound : ∀ z : Z, z ∉ V → n ≤ Order.coheight z) :
    ∃ s : Γ(L.obj, U), ∀ z : Z, z ∉ V ⊔ f ⁻¹ᵁ L.obj.nonvanishingLocus s →
      n + 1 ≤ Order.coheight z := by
  obtain ⟨T, ft, cl, ir, eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      V.isOpen.isClosed_compl
  let p (Y : T) := (ir Y Y.property).genericPoint
  have fin := ft.to_subtype
  obtain ⟨s, mem⟩ := avoid L k (fun y ↦ f (p y)) (fun y ↦ gen (p y))
  refine ⟨s, fun z hz ↦ ?_⟩
  obtain ⟨Y, hy, zy⟩ := Set.mem_sUnion.mp (eq.le (show z ∉ V from fun b ↦ hz (Or.inl b)))
  let y : T := ⟨Y, hy⟩
  have e : closure {p y} = Y :=
    (ir Y hy).isGenericPoint_genericPoint_closure.trans (cl Y hy).closure_eq
  have outside : p y ∉ V :=
    eq.ge (Set.subset_sUnion_of_mem hy (e.le (subset_closure rfl)))
  have le : z ≤ p y := specializes_iff_mem_closure.mpr (e.ge zy)
  have ne : z ≠ p y := fun h ↦ hz (Or.inr (h.symm ▸
    (show p y ∈ f ⁻¹ᵁ L.obj.nonvanishingLocus s from mem y)))
  have lt : z < p y := lt_of_le_not_ge le fun h ↦ ne
    (Specializes.antisymm (Scheme.le_iff_specializes.mp h) (Scheme.le_iff_specializes.mp le)).eq
  exact (add_le_add (bound _ outside) le_rfl).trans (Order.coheight_add_one_le lt)

include k gen in
theorem two (dim : topologicalKrullDim Z = 1) :
    ∃ a b : Γ(L.obj, U),
      f ⁻¹ᵁ L.obj.nonvanishingLocus a ⊔ f ⁻¹ᵁ L.obj.nonvanishingLocus b = ⊤ := by
  obtain ⟨a, ha⟩ := cut L k f gen ⊥ 0 (by simp)
  obtain ⟨b, hb⟩ := cut L k f gen _ _ ha
  refine ⟨a, b, top_unique fun z _ ↦ ?_⟩
  by_contra miss
  have hz := TauCeti.coheight_le_topologicalKrullDim z
  rw [dim] at hz
  rw [bot_sup_eq] at hb
  exact (by norm_num : ¬ (0 : ℕ∞) + 1 + 1 ≤ 1) ((hb z miss).trans (WithBot.coe_le_coe.mp hz))

end Pencil

end Surfaces.Eff
