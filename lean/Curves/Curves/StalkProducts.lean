/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.StalkDefect
public import Curves.TateDegree

/-! # The free rank factor for stalk defects -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.PowerSpan

open Module Modification

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))]

variable {q : ℕ}

omit [f.IsOver (Spec (.of k))] in
theorem stalk_finite [LocallyOfFiniteType f] (x : X) (hq : 0 < q)
    (h : HasPowers q (f.stalkMap x).hom) :
    let _ := (f.stalkMap x).hom.toAlgebra
    Module.Finite (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
  intro alg
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  have : IsLocalHom (algebraMap A B) := f.toLRSHom.prop _
  have : Algebra.EssFiniteType A B :=
    RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap f x)
  exact Surfaces.Red.Canonical.finite hq h

variable [IsIntegral X] [Y.IsCurveOver k] [IsRegular Y] [IsFinite f] [IsDominant f]

omit [X.Over (Spec (.of k))] [f.IsOver (Spec (.of k))] in
include k in
theorem stalk_free (x : X) (hq : 0 < q) (h : HasPowers q (f.stalkMap x).hom) :
    let _ := (f.stalkMap x).hom.toAlgebra
    Module.Free (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
  intro alg
  have := Cover.flat k f
  have := stalk_finite f x hq h
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f _
  exact Module.free_of_flat_of_isLocalRing

omit [X.Over (Spec (.of k))] [f.IsOver (Spec (.of k))] in
include k in
theorem stalk_rank (x : X) (hq : 0 < q) (h : HasPowers q (f.stalkMap x).hom) :
    let _ := (f.stalkMap x).hom.toAlgebra
    let _ := f.functionFieldMap.hom.toAlgebra
    finrank (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) =
      finrank Y.functionField X.functionField := by
  intro alg alg'
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  have := stalk_finite f x hq h
  have := stalk_free k f x hq h
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (f.stalkMap_injective_of_isDominant x)
  let _ := ((algebraMap B X.functionField).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B X.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A Y.functionField X.functionField :=
    .of_algebraMap_eq fun a ↦ (f.functionFieldMap_algebraMap_stalk x a).symm
  exact (IsFractionRing.finrank_eq A Y.functionField B X.functionField).symm

variable (g : Y ⟶ Z) [g.IsOver (Spec (.of k))] (x : X) {p e : ℕ} [ExpChar k p]

omit [IsIntegral X] [Y.IsCurveOver k] [IsRegular Y] [IsFinite f] [IsDominant f]
  [ExpChar k p] in
theorem comp_range (hf : HasPowers (p ^ e) (f.stalkMap x).hom)
    (hg : HasPowers p (g.stalkMap (f x)).hom) (c : X.presheaf.stalk x) :
    c ^ (p * p ^ e) ∈ ((stalkAlg k f x).comp (stalkAlg k g (f x))).range := by
  obtain ⟨d, hd⟩ := hf c
  obtain ⟨b, hb⟩ := hg d
  refine ⟨b, ?_⟩
  change (f.stalkMap x).hom ((g.stalkMap (f x)).hom b) = _
  rw [hb, map_pow, hd, ← pow_mul, mul_comm]

theorem lower_step (hf : HasPowers (p ^ e) (f.stalkMap x).hom)
    (hg : HasPowers p (g.stalkMap (f x)).hom)
    [FiniteDimensional k (Z.presheaf.stalk (g (f x)) ⧸ defect k p (stalkAlg k g (f x)))]
    [FiniteDimensional k (Z.presheaf.stalk ((f ≫ g) x) ⧸
      defect k (p ^ (e + 1)) (stalkAlg k (f ≫ g) x))]
    (hl : Lifts k (p ^ (e + 1)) (X.presheaf.stalk x))
    (hl' : Lifts k (p ^ e) (Y.presheaf.stalk (f x)))
    (a : Y.presheaf.stalk (f x)) (ha : a ≠ 0)
    (hd : ∀ b, a ^ p * stalkAlg k g (f x) b ∈ powers k p (Y.presheaf.stalk (f x))) :
    let _ := f.functionFieldMap.hom.toAlgebra
    finrank Y.functionField X.functionField * localDefect k g p (f x) ≤
      localDefect k (f ≫ g) (p ^ (e + 1)) x := by
  intro alg
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  have hq := pow_pos (expChar_pos k p) e
  have := stalk_finite f x hq hf
  have := stalk_free k f x hq hf
  have : FaithfulSMul (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (f.stalkMap_injective_of_isDominant x)
  have := expChar_of_injective_algebraMap
    (algebraMap k (Y.presheaf.stalk (f x))).injective p
  have ht : FiniteDimensional k (Z.presheaf.stalk ((f ≫ g) x) ⧸
      defect k (p ^ (e + 1)) (stalkAlg k (f ≫ g) x)) := inferInstance
  rw [pow_succ'] at hl
  unfold localDefect
  rw [pow_succ', stalkAlg_comp] at ht ⊢
  have : FiniteDimensional k (Z.presheaf.stalk (g (f x)) ⧸
      defect k (p * p ^ e) ((IsScalarTower.toAlgHom k
        (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)).comp (stalkAlg k g (f x)))) := ht
  rw [← stalk_rank k f x hq hf]
  exact lower_bound (stalkAlg k g (f x)) hl hl' (comp_range k f g x hf hg) a ha hd

end Curves.PowerSpan
