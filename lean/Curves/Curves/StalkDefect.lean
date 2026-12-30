/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerResidue
public import Curves.RadicialStage
public import Curves.CompletedIso

/-! # Defects of powers on stalks and residue degrees -/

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


theorem stalkAlg_comp (g : Y ⟶ Z) [g.IsOver (Spec (.of k))] (x : X) :
    stalkAlg k (f ≫ g) x = (stalkAlg k f x).comp (stalkAlg k g (f x)) := by
  ext a
  exact ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp f g x) a

def localDefect (q : ℕ) (x : X) :=
  finrank k (Y.presheaf.stalk (f x) ⧸ defect k q (stalkAlg k f x))

variable {p : ℕ} [ExpChar k p]

theorem residue_growth [X.IsCurveOver k] (x : closedPoints X)
    (hp : HasPowers p (f.stalkMap x.val).hom)
    [FiniteDimensional k (Y.presheaf.stalk (f x.val) ⧸ defect k p (stalkAlg k f x.val))]
    (hs : ¬ Algebra.IsSeparable k (Y.residueField (f x.val)))
    (hz : localDefect k f p x.val = 0) :
    p * finrank k (Y.residueField (f x.val)) ≤ finrank k (X.residueField x.val) := by
  let F := Y.residueField (f x.val)
  let E := X.residueField x.val
  let _ := (f.residueFieldMap x.val).hom.toAlgebra
  have : IsScalarTower k F E :=
    .of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x.val c).symm
  have := finite_residueField k x
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap k F).injective p
  have : IsPurelyInseparable F E := (isPurelyInseparable_iff_pow_mem F p).mpr
    fun b ↦ ⟨1, HasPowers.residue f x.val (by rwa [pow_one]) b⟩
  apply degree_growth (E := E) hs
  intro b
  obtain ⟨a, rfl⟩ := Y.residue_surjective (f x.val) b
  change (Y.residue (f x.val) ≫ f.residueFieldMap x.val) a ∈ _
  rw [Scheme.residue_residueFieldMap, ConcreteCategory.comp_apply]
  exact residue_span ((zero_iff (stalkAlg k f x.val)).mp hz a)

theorem nonsep_source (x : X) (hs : ¬ Algebra.IsSeparable k (Y.residueField (f x))) :
    ¬ Algebra.IsSeparable k (X.residueField x) := by
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    .of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  exact fun _ ↦ hs (Algebra.isSeparable_tower_bot_of_isSeparable k _ (X.residueField x))

variable (g : Y ⟶ Z) [g.IsOver (Spec (.of k))] (x : X) {e : ℕ}
  [FiniteDimensional k (Y.presheaf.stalk (f x) ⧸ defect k (p ^ e) (stalkAlg k f x))]
  [FiniteDimensional k (Z.presheaf.stalk ((f ≫ g) x) ⧸
    defect k (p ^ (e + 1)) (stalkAlg k (f ≫ g) x))]

theorem upper_step (hl : Lifts k p (X.presheaf.stalk x))
    (h : HasPowers p (g.stalkMap (f x)).hom) :
    localDefect k f (p ^ e) x ≤ localDefect k (f ≫ g) (p ^ (e + 1)) x := by
  have ht : FiniteDimensional k (Z.presheaf.stalk ((f ≫ g) x) ⧸
      defect k (p ^ (e + 1)) (stalkAlg k (f ≫ g) x)) := inferInstance
  unfold localDefect
  rw [pow_succ, stalkAlg_comp] at ht ⊢
  have : FiniteDimensional k (Z.presheaf.stalk (g (f x)) ⧸
      defect k (p ^ e * p) ((stalkAlg k f x).comp (stalkAlg k g (f x)))) := ht
  exact upper_bound (stalkAlg k g (f x)) (stalkAlg k f x) (e := e) (expChar_pos k p) hl h

theorem zero_step
    [FiniteDimensional k (Z.presheaf.stalk (g (f x)) ⧸ defect k p (stalkAlg k g (f x)))]
    (h : localDefect k f (p ^ e) x = 0)
    (h' : localDefect k g p (f x) = 0) :
    localDefect k (f ≫ g) (p ^ (e + 1)) x = 0 := by
  have ht : FiniteDimensional k (Z.presheaf.stalk ((f ≫ g) x) ⧸
      defect k (p ^ (e + 1)) (stalkAlg k (f ≫ g) x)) := inferInstance
  have := expChar_of_injective_algebraMap (algebraMap k (X.presheaf.stalk x)).injective p
  unfold localDefect
  rw [pow_succ, stalkAlg_comp] at ht ⊢
  have : FiniteDimensional k (Z.presheaf.stalk (g (f x)) ⧸
      defect k (p ^ e * p) ((stalkAlg k f x).comp (stalkAlg k g (f x)))) := ht
  exact zero_comp (stalkAlg k g (f x)) (stalkAlg k f x) (r := p ^ e) (p := p) h' h

end Curves.PowerSpan
