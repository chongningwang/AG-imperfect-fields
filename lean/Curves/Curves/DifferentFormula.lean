/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.StalkTrace

/-! # Euler characteristic and the different of a separable cover -/

@[expose] public section
noncomputable section

open IsDedekindDomain

namespace Curves

namespace Different

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The different exponent at each prime of the integral closure, weighted by the full
residue degree over the base DVR. -/
def branchSum : ℕ :=
  let B := integralClosure A L
  haveI := IsIntegralClosure.isDedekindDomain A K L B
  haveI := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  haveI := FaithfulSMul.of_field_isFractionRing A B K L
  haveI : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective A B)
  ∑ᶠ w : {w : HeightOneSpectrum B //
      w.asIdeal.LiesOver (IsDiscreteValuationRing.maximalIdeal A).asIdeal},
    multiplicity w.val.asIdeal (differentIdeal A B) * w.val.asIdeal.inertiaDeg A

theorem length_eq_branchSum :
    Module.length A (traceCokernel A (integralClosure A L)) = branchSum A K L := by
  classical
  let B := integralClosure A L
  have := IsIntegralClosure.finite A K L B
  have := IsIntegralClosure.isDedekindDomain A K L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have := FaithfulSMul.of_field_isFractionRing A B K L
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective A B)
  let v := IsDiscreteValuationRing.maximalIdeal A
  let W := {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal}
  let _ : Fintype W := Fintype.ofFinite _
  refine (semilocal_traceCokernel_length A B K L).trans ?_
  unfold branchSum
  simp only [finsum_eq_sum_of_fintype, Nat.cast_sum, Nat.cast_mul]
  rfl

end Different

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Cover

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [IsIntegral X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f]

/-- Sum of the different exponents over one closed point of the base, with relative
residue degrees. -/
def differentAt (hs : Separable f) (y : closedPoints Y) : ℕ :=
  letI := localAction f y.val
  letI := f.functionFieldMap.hom.toAlgebra
  haveI : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  haveI := flat k f
  haveI := finiteExtension f
  haveI : Algebra.IsSeparable Y.functionField X.functionField := hs
  haveI := closedPoint_dvr k y
  Different.branchSum (Y.presheaf.stalk y.val) Y.functionField X.functionField

variable [IsNormalScheme X]

/-- Local different formula for the actual sheaf trace cokernel. -/
theorem trace_stalk_length (hs : Separable f) (y : closedPoints Y) :
    letI := flat k f
    letI := normal k Y
    Module.length (Y.presheaf.stalk y.val)
      ((cokernel (pairing f) : Y.Modules).presheaf.stalk y.val) = differentAt k f hs y := by
  let _ := localAction f y.val
  let _ := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField X.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k f
  have := normal k Y
  have := finiteExtension f
  have : Algebra.IsSeparable Y.functionField X.functionField := hs
  have := closedPoint_dvr k y
  have := Scheme.IsCurveOver.isNoetherian k Y
  obtain ⟨e⟩ := nonempty_traceCokernelEquiv f y.val hs
  exact e.length_eq.trans
    (Different.length_eq_branchSum (Y.presheaf.stalk y.val) Y.functionField X.functionField)

/-- The sums of different exponents vanish outside finitely many closed points. -/
theorem differentAt_finite_support (hs : Separable f) :
    (Function.support (differentAt k f hs)).Finite := by
  have := flat k f
  have := normal k Y
  have hf := (pairing_finite_support k f hs).preimage
    (Set.injOn_of_injective (Subtype.val_injective (p := fun y ↦ y ∈ closedPoints Y)))
  apply hf.subset
  intro y hy
  by_contra h
  have : Subsingleton ((cokernel (pairing f) : Y.Modules).presheaf.stalk y.val) :=
    not_nontrivial_iff_subsingleton.mp h
  have he := trace_stalk_length k f hs y
  rw [Module.length_eq_zero, eq_comm, Nat.cast_eq_zero] at he
  exact hy he

/-- The Euler characteristic difference is the sum of different exponents, grouped by the
closed points of the base. -/
theorem euler_sub_eq_different [X.Over (Spec (.of k))] [f.IsOver (Spec (.of k))]
    (hs : Separable f) :
    eulerCharBelow k Y ((ihom (functions f)).obj (𝟙_ Y.Modules)) 2 -
      eulerCharBelow k X (𝟙_ X.Modules) 2 =
      ∑ᶠ y : closedPoints Y, (Module.finrank k (Y.residueField y.val) : ℤ) *
        differentAt k f hs y := by
  rw [trace_length_over k f hs]
  exact finsum_congr fun y ↦ by rw [trace_stalk_length k f hs, ENat.toNat_natCast]

/-- Nonnegativity of the separable contribution before applying Riemann–Roch. -/
theorem euler_le_dual [X.Over (Spec (.of k))] [f.IsOver (Spec (.of k))] (hs : Separable f) :
    eulerCharBelow k X (𝟙_ X.Modules) 2 ≤
      eulerCharBelow k Y ((ihom (functions f)).obj (𝟙_ Y.Modules)) 2 := by
  rw [← sub_nonneg, euler_sub_eq_different k f hs]
  exact finsum_nonneg fun _ ↦ mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

end Cover

end Curves
