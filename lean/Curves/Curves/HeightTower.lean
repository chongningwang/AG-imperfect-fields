/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.SeparableFactor
public import Curves.PowerDescent
public import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-! # Splitting a finite cover into maps of height at most one -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves

theorem HasPowers.split {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p e : ℕ} [ExpChar L p] (h : HasPowers (p ^ (e + 1)) (algebraMap K L)) :
    ∃ E : IntermediateField K L, HasPowers p (algebraMap K E) ∧
      HasPowers (p ^ e) (algebraMap E L) := by
  let F := (⊥ : IntermediateField K L)
  let B := F.toSubfield.comap (frobenius L p)
  have hc (x : K) : algebraMap K L x ∈ B :=
    F.toSubfield.pow_mem (F.algebraMap_mem x) p
  let E := Subfield.toIntermediateField _ hc
  refine ⟨E, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ : ∃ x : K, algebraMap K L x = y.val ^ p := y.property
    exact ⟨x, Subtype.ext hx⟩
  · intro y
    have hy : y ^ p ^ e ∈ E := by
      change (y ^ p ^ e) ^ p ∈ F
      rw [← pow_mul, ← pow_succ]
      exact h y
    exact ⟨⟨_, hy⟩, rfl⟩

namespace Cover

section

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f]

def FieldPowers (q : ℕ) := HasPowers q f.functionFieldMap.hom

theorem FieldPowers.of_purelyInseparable {p e : ℕ} [ExpChar Y.functionField p]
    (hpure : let _ := f.functionFieldMap.hom.toAlgebra
             IsPurelyInseparable Y.functionField X.functionField)
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
          Module.finrank Y.functionField X.functionField = p ^ e) :
    FieldPowers f (p ^ e) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have : FiniteDimensional Y.functionField X.functionField :=
    Module.finite_of_finrank_pos (hd.symm ▸ pow_pos (expChar_pos Y.functionField p) e)
  exact fun x ↦ TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow _ _ p hd.le x

end

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

theorem FieldPowers.factor {p e : ℕ} [ExpChar k p] (h : FieldPowers f (p ^ (e + 1))) :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : Z.IsCurveOver k) (_ : IsRegular Z)
      (π : X ⟶ Z) (g : Z ⟶ Y) (_ : IsDominant π) (_ : IsFinite π) (_ : π.IsOver (Spec (.of k)))
      (_ : IsDominant g) (_ : IsFinite g) (_ : g.IsOver (Spec (.of k))),
      π ≫ g = f ∧ FieldPowers π (p ^ e) ∧ FieldPowers g p := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have := flat k f
  have := finiteExtension f
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  obtain ⟨E, hl, hu⟩ := HasPowers.split (K := Y.functionField) (L := X.functionField)
    (e := e) (p := p) h
  obtain ⟨d⟩ := exists_intermediateCurve k f E E.val.toRingHom (fun _ ↦ rfl)
  refine ⟨d.Z, d.overK, d.curve, d.regular, d.π, d.h, d.πDominant, d.πFinite, d.πOver,
    d.hDominant, d.hFinite, d.hOver, d.comp, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := hu x
    exact ⟨d.equiv.symm a, (d.upper _).trans (by rw [d.equiv.apply_symm_apply]; exact ha)⟩
  · intro x
    obtain ⟨a, ha⟩ := hl (d.equiv x)
    exact ⟨a, d.equiv.injective (by rw [d.lower, map_pow, ha])⟩

end Cover
end Curves
