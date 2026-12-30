/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.StalkLayer
public import Ramification.NaturalResidue
public import Curves.GenericInjection

/-! # Filtration loss of a possibly nonreduced twist -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

open Curves.ConstantExtension Curves.GenericFiltration
attribute [local instance] Curves.ConstantExtension.over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsRegular C]
  {p e : ℕ} [ExpChar k p] (hK : Curves.HasPowers (p ^ e) (algebraMap k K))

omit [IsRegular C] in
theorem base_noetherian : IsLocallyNoetherian (base k K C) := by
  have := Curves.ConstantExtension.proper k K C
  exact LocallyOfFiniteType.isLocallyNoetherian (base k K C ↘ Spec (.of K))

omit [IsRegular C] in
theorem filtration_end (x : base k K C) :
    letI := irreducible k K C hK
    contracted (base k K C) x (depth (base k K C)) = ⊥ := by
  have := irreducible k K C hK
  have := base_noetherian k K C
  rw [contracted_last]
  exact bot_unique fun a ha ↦ generic_injective k K C hK x (ha.trans (map_zero _).symm)

omit [IsRegular C] in
theorem filtration_start (x : base k K C) :
    letI := irreducible k K C hK
    contracted (base k K C) x 1 = nilradical ((base k K C).presheaf.stalk x) := by
  have := irreducible k K C hK
  exact contracted_one_eq _ _ (generic_injective k K C hK x)

/-- Normalize the reduction and sum over the contracted generic filtration. -/
def constantLayers : LayerTerm (p ^ e) := by
  let T := base k K C
  have := irreducible k K C hK
  have := base_noetherian k K C
  let W := T.nilradical.subscheme
  have := reduction_curve k K C hK
  let ν := (W.fromSpecStalk (genericPoint W)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of K))
  let _ : ((W.fromSpecStalk (genericPoint W)).normalization).Over (Spec (.of K)) :=
    ⟨ν ≫ W ↘ Spec (.of K)⟩
  have : ν.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsCurveOver.isRegular_normalization (X := W) K
  have h := reduction_powers k K C hK ν
  exact filtrationTerm K ν (p ^ e) h.1 (pow_pos (expChar_pos k p) e)
    (fun x ↦ h.2 x.val) T.nilradical.subschemeι

variable (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  (p e : ℕ) [Fact p.Prime] [CharP k p]

def twistLayers : LayerTerm (p ^ e) :=
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  constantLayers k k X (frobenius_powers k p e)

theorem twistLayers_linear :
    LinearPolynomial (twistLayers k X p e).loss 0
      (Polynomial.expand ℚ (p ^ e) (twistLayers k X p e).polynomial) :=
  (twistLayers k X p e).linear (pow_pos (expChar_pos k p) e)

theorem twistLayers_slope :
    HasDerivAt (twistLayers k X p e).loss ((twistLayers k X p e).colength : ℝ) 0 :=
  (twistLayers k X p e).slope

end Ramification.Curve
