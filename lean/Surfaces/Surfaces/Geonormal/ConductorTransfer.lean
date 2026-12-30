/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ConductorDivisor
public import Surfaces.Eff.FiniteNonnormal
import all Surfaces.Geonormal.ConductorDivisor
import TauCeti.RingTheory.Flat.IntegrallyClosed

/-! # Divisibility of the conductor after algebraic field extension -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Scheme.IdealSheafData Order

namespace Surfaces.Geonormal.Conductor

universe u
variable {X Y S T : Scheme.{u}}

/-- Normality descends to the finite stage by faithful flatness on stalks. -/
theorem normal_stage (g : Y ⟶ X) [Surjective g] [Flat g] [IsIntegral X] [IsNormalScheme Y] :
    IsNormalScheme X := by
  refine ⟨fun _ ↦ inferInstance, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := g.surjective x
  algebraize [(g.stalkMap y).hom]
  have : Module.FaithfullyFlat (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) :=
    g.faithfullyFlat_stalkMap y (Flat.stalkMap g y)
  exact TauCeti.IsIntegrallyClosed.of_faithfullyFlat _ (Y.presheaf.stalk y)

/-- Going down gives the reverse of the integral coheight inequality. -/
theorem coheight_eq (g : Y ⟶ X) [IsIntegralHom g] [Flat g] (x : Y) :
    coheight x = coheight (g x) := by
  obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := g x) (U := ⊤) trivial
  have hv := hu.preimage g
  let := (g.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := ⟨g.isIntegral_app U hu⟩
  let a : Spec Γ(Y, g ⁻¹ᵁ U) := hv.primeIdealOf ⟨x, hx⟩
  let b : Spec Γ(X, U) := hu.primeIdealOf ⟨g x, hx⟩
  have eq : a.asIdeal.under Γ(X, U) = b.asIdeal := by
    have e := IsAffineOpen.comap_primeIdealOf_appLE U hu (g ⁻¹ᵁ U) hv le_rfl hx
    rw [Scheme.Hom.appLE_eq_app] at e
    exact congrArg PrimeSpectrum.asIdeal e
  have e₁ : hv.fromSpec a = x := hv.fromSpec_primeIdealOf _
  have e₂ : hu.fromSpec b = g x := hu.fromSpec_primeIdealOf _
  have e₃ := coheight_eq_of_isOpenImmersion hv.fromSpec (x := a)
  have e₄ := coheight_eq_of_isOpenImmersion hu.fromSpec (x := b)
  rw [e₁] at e₃
  rw [e₂] at e₄
  rw [e₃, e₄, ← idealHeight_eq_coheight, ← idealHeight_eq_coheight, ← eq]
  have flat := g.flat_appLE hu hv le_rfl
  rw [Scheme.Hom.appLE_eq_app] at flat
  have : Module.Flat Γ(X, U) Γ(Y, g ⁻¹ᵁ U) := RingHom.flat_algebraMap_iff.mp flat
  exact Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown _

variable [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
  [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] {p : ℕ}

/-- A prime upstairs sees the order downstairs multiplied by its ramification index.
Changing the generator of the extended ideal does not change this order. -/
theorem divisible_comap (g : Y ⟶ X) [Flat g] [IsIntegralHom g] [IsDominant g]
    (I : X.IdealSheafData) (dvd : ConductorDivisible I p) :
    ConductorDivisible (I.comap g) p := by
  intro i mem b hb eb
  rw [support_comap] at mem
  have cod : coheight (g i) = 1 := (coheight_eq g i).symm.trans i.property
  let j : CodimensionOnePoint X := ⟨g i, cod⟩
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ cod
  obtain ⟨a, ea⟩ := Submodule.IsPrincipal.principal (I.stalkIdeal (g i))
  rw [stalkIdeal_comap, ea, Ideal.map_span, Set.image_singleton] at eb
  let c := (g.stalkMap i).hom a
  have cb : c ∣ b := Ideal.span_singleton_le_span_singleton.mp eb.ge
  have bc : b ∣ c := Ideal.span_singleton_le_span_singleton.mp eb.le
  have hc := ne_zero_of_dvd_ne_zero hb cb
  have ha : a ≠ 0 := fun zero ↦ hc (by unfold c; rw [zero, map_zero])
  have eq := le_antisymm (ord_le_of_dvd i hc bc) (ord_le_of_dvd i hb cb)
  obtain ⟨e, _, scale⟩ := order_scale g i j rfl
  rw [eq, ← g.functionFieldMap_algebraMap_stalk, scale]
  exact dvd_mul_of_dvd_right (dvd j mem a ha ea) e

/-- The source conductor commutes with the flat base change square. -/
theorem divisible_pullback {g : Y ⟶ X} {m : Y ⟶ S} {μ : X ⟶ T} {v : S ⟶ T}
    [IsFinite m] [IsFinite μ] [Flat v] [IsIntegralHom v] [Surjective v]
    (sq : IsPullback g m μ v) (dvd : ConductorDivisible (sourceConductor μ) p) :
    ConductorDivisible (sourceConductor m) p := by
  have : IsIntegralHom g := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Flat g := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback sq.flip inferInstance
  have h := divisible_comap g _ dvd
  rw [sourceConductor, Scheme.Hom.conductor_eq_comap_of_isPullback sq, ← comap_comp, ← sq.w]
  simpa only [sourceConductor, comap_comp] using h

variable {k K : Type u} [Field k] [Field K]

/-- The divisibility statement of NT24, Corollary 5.10, for finite extensions
of the ground field of this particular surface. The field map need not be the
default algebra structure, so this includes the finite Frobenius map. -/
def FiniteDivisibility (x : X ⟶ Spec (.of k)) (p : ℕ) : Prop :=
  ∀ (l : Type u) [Field l] (u : Spec (.of l) ⟶ Spec (.of k)) [IsFinite u]
    {A : Scheme.{u}} (a : A ⟶ X) (b : A ⟶ Spec (.of l)), IsPullback a b x u →
    ∀ {R : Scheme.{u}} [IsIntegral R] [IsNormalScheme R] [IsNoetherian R]
      (μ : R ⟶ A) [IsFinite μ] [IsModification μ], ConductorDivisible (sourceConductor μ) p

omit [IsIntegral X] [IsNormalScheme X] [AlgebraicGeometry.IsNoetherian X] in
/-- Descend the given finite modification to a finite subextension. Its source
is already normal there by faithful flatness. The original modification is its
base change, so its conductor orders inherit divisibility. -/
theorem algebraic_change {x : X ⟶ Spec (.of k)} [IsProper x]
    {a : S ⟶ X} {b : S ⟶ Spec (.of K)} {u : Spec (.of K) ⟶ Spec (.of k)}
    [IsIntegralHom u] [IsIntegral S] (sq : IsPullback a b x u)
    (m : Y ⟶ S) [IsFinite m] [IsModification m] (nt : FiniteDivisibility x p) :
    ConductorDivisible (sourceConductor m) p := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective u
  let _ := φ.hom.toAlgebra
  have : Algebra.IsIntegral k K :=
    algebraMap_isIntegral_iff.mp (IsIntegralHom.SpecMap_iff.mp inferInstance)
  have : IsProper b := MorphismProperty.of_isPullback sq inferInstance
  have := isNoetherian_of_finiteType b
  obtain ⟨s, R, A, v, g, μ, β, y, _, stage, base, mv⟩ :=
    FieldLimit.exists_stage x (K := K) sq m
  let F := FieldLimit.stage k K s
  have fd : FiniteDimensional k F :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ ↦ Algebra.IsIntegral.isIntegral _)
  have : IsFinite (Spec.algebraMap k F) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr fd)
  have : IsIntegralHom (Spec.algebraMap F K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom g := MorphismProperty.of_isPullback base.flip inferInstance
  have : Flat g := MorphismProperty.of_isPullback base.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback base.flip inferInstance
  have := FieldLimit.integral_descend g
  have := FieldLimit.pull_integral mv
  have := FieldLimit.descend_modification mv
  have : IsFinite μ := MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) mv.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance
  have : Flat v := MorphismProperty.of_isPullback mv.flip inferInstance
  have : Surjective v := MorphismProperty.of_isPullback mv.flip inferInstance
  have := normal_stage v
  have : IsProper β := MorphismProperty.of_isPullback stage inferInstance
  have := isNoetherian_of_finiteType (μ ≫ β)
  exact divisible_pullback mv (nt F (Spec.algebraMap k F) y β stage μ)

end Surfaces.Geonormal.Conductor
