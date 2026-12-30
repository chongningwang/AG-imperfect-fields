/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.LocalPushout
public import Curves.QuotientLength
public import Curves.CompletedDelta

/-! # Length of a branch and its residue-weighted delta -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Modification

open Module

variable {V W : Scheme.{u}} (f : V ⟶ W)

def branchLength (x : V) : ℕ∞ :=
  let _ := (f.stalkMap x).hom.toAlgebra
  Module.length (W.presheaf.stalk (f x))
    (V.presheaf.stalk x ⧸ (1 : Submodule (W.presheaf.stalk (f x)) (V.presheaf.stalk x)))

theorem branchLength_mono {V' W' : Scheme.{u}} {g : V' ⟶ W'} {a : V' ⟶ V} {b : W' ⟶ W}
    (h : IsPullback g a b f) [Flat b] (i : Function.Injective g)
    (K : Type u) [Field K] [W'.Over (Spec (.of K))] {p e : ℕ} [ExpChar K p]
    (x : V') (hp : HasPowers (p ^ e) (f.stalkMap (a x)).hom) :
    branchLength f (a x) ≤ branchLength g x := by
  have he : b (g x) = f (a x) := congrArg (fun m : V' ⟶ W ↦ m x) h.w
  let r := eqToHom (congrArg W.presheaf.stalk he.symm) ≫ b.stalkMap (g x)
  have hf : r.hom.Flat ∧ IsLocalHom r.hom := by
    unfold r
    generalize f (a x) = z at he ⊢
    subst z
    simp only [eqToHom_refl, Category.id_comp]
    exact ⟨Flat.stalkMap b _, inferInstance⟩
  have := hf.2
  have sq := stalk_pushout h x r (stalk_transport _ _ he) i K hp
  exact quotient_length_pushout _ _ _ _ hf.1 sq

variable (k : Type u) [Field k] [V.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  [f.IsOver (Spec (.of k))] [IsFinite f] [IsModification f] [W.IsCurveOver k] [V.IsCurveOver k]
  (hi : Function.Injective f)

omit [V.IsCurveOver k] in
include hi k in
theorem branchLength_finite (x : V) : branchLength f x ≠ ⊤ := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  have := finite_localQuotient f k x (fun _ h ↦ hi h)
  let R := W.presheaf.stalk (f x)
  let B := V.presheaf.stalk x
  let M := B ⧸ (1 : Submodule R B)
  have : IsArtinian R M := isArtinian_of_tower k inferInstance
  have : IsNoetherian R M := isNoetherian_of_tower k inferInstance
  exact Module.length_ne_top

include hi in
theorem completedDelta_length (x : V) :
    completedDelta f k x =
      (branchLength f x).toNat * finrank k (W.residueField (f x)) := by
  rw [(completed_spec f k x (fun _ h ↦ hi h)).2]
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  exact TauCeti.finrank_eq_length_mul_finrank_residueField k (W.presheaf.stalk (f x))
    (V.presheaf.stalk x ⧸ (1 : Submodule (W.presheaf.stalk (f x)) (V.presheaf.stalk x)))

omit [IsFinite f] [IsModification f] [W.IsCurveOver k] in
theorem residue_degree_le (x : closedPoints V) :
    finrank k (W.residueField (f x.val)) ≤ finrank k (V.residueField x.val) := by
  have := finite_residueField k x
  let φ : W.residueField (f x.val) →ₐ[k] V.residueField x.val :=
    { (f.residueFieldMap x.val).hom with commutes' := f.residueFieldMap_algebraMap k x.val }
  exact LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective

include hi in
theorem branch_quotient_le (x : closedPoints V) :
    completedDelta f k x.val / finrank k (V.residueField x.val) ≤
      (branchLength f x.val).toNat := by
  have := finite_residueField k x
  rw [completedDelta_length f k hi]
  apply Nat.le_of_mul_le_mul_right _ (finrank_pos (R := k) (M := V.residueField x.val))
  exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (residue_degree_le f k x))

include hi in
theorem branchLength_le (x : closedPoints V) :
    (branchLength f x.val).toNat ≤ completedDelta f k x.val := by
  have : FiniteDimensional k (W.residueField (f x.val)) :=
    finite_residueField k (Cover.onClosed f x)
  rw [completedDelta_length f k hi]
  exact Nat.le_mul_of_pos_right _ finrank_pos

end Curves.Modification
