/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.RelativeDivisibility
public import Curves.TateReduction
public import Curves.HeightOne.Homeomorphism
public import Curves.RiemannHurwitz

/-! # Euler characteristic and degree in height one -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red Surfaces.Red.Canonical SchemeWeilDivisor Scheme.Modules

universe u

namespace Curves.Cover

variable {p : ℕ}

theorem FieldPowers.stalk {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y]
    (f : X ⟶ Y) [IsDominant f] [IsFinite f] (h : FieldPowers f p) (x : X) :
    Frobenius.HeightOne p (f.stalkMap x).hom := by
  obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x))
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  exact HasPowers.stalk f x hx (hu.preimage f) (affine_of_field f h hu)

theorem tate_arithmetic {a b d : ℤ} {n : ℕ} (hd : (↑(p - 1) : ℤ) ∣ d)
    (hp : 0 < p) (eq : a + (d + a) = 2 * (((p ^ n : ℕ) : ℤ) * b)) :
    (↑(p - 1) : ℤ) ∣ 2 * (b - a) := by
  have h : (↑(p - 1) : ℤ) ∣ ((p ^ n : ℕ) : ℤ) - 1 := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (pow_pos hp _)]
    exact Int.natCast_dvd_natCast.mpr (Nat.sub_one_dvd_pow_sub_one p n)
  convert dvd_sub hd (dvd_mul_of_dvd_left h (2 * b)) using 1
  linear_combination -eq

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

omit [f.IsOver (Spec (.of k))] in
theorem tate_degree [ExpChar k p] (hp : 1 < p) (h : FieldPowers f p) :
    let _ := Scheme.IsCurveOver.isNoetherian k X
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ D : SchemeWeilDivisor X, FiniteDuality Y.functionField D ∧
      (↑(p - 1) : ℤ) ∣ relativeDegree (X ↘ Spec (.of k)) D := by
  intro _ _
  have := Scheme.IsCurveOver.isNoetherian k Y
  have := expChar_of_injective_algebraMap (algebraMap k Y.functionField).injective p
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  have height := h.stalk f
  obtain ⟨D, dual⟩ := exists_duality f hp height
  obtain ⟨fin, ht⟩ := height_at f (by omega) (genericPoint X) height
  have := inseparable ht
  obtain ⟨n, dim⟩ := IsPurelyInseparable.finrank_eq_pow Y.functionField X.functionField p
  exact ⟨D, dual, HeightOne.degree_dvd k
    (HeightOne.dual_multiple hp ht dim (local_bases f hp height dim) dual)⟩

theorem tate_of_pushforward [ExpChar k p] (hp : 1 < p) (h : FieldPowers f p)
    (dualIso : let _ := Scheme.IsCurveOver.isNoetherian k X
               let _ := Scheme.IsCurveOver.isNoetherian k Y
               let _ := f.functionFieldMap.hom.toAlgebra
               let _ := flat k f
               let _ : ∀ t : CodimensionOnePoint X,
                   IsDiscreteValuationRing (X.presheaf.stalk (t : X)) :=
                 fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
               ∀ D : SchemeWeilDivisor X, FiniteDuality Y.functionField D →
                 Nonempty ((pushforward f).obj D.sheaf ≅ (bundle f).dual.obj)) :
    (↑(p - 1) : ℤ) ∣ 2 * (eulerCharBelow k Y (𝟙_ Y.Modules) 2 -
      eulerCharBelow k X (𝟙_ X.Modules) 2) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have := Scheme.IsCurveOver.isNoetherian k Y
  let _ := f.functionFieldMap.hom.toAlgebra
  have := flat k f
  have (t : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (t : X)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨D, dual, hd⟩ := tate_degree k f hp h
  obtain ⟨i⟩ := dualIso D dual
  have := expChar_of_injective_algebraMap (algebraMap k Y.functionField).injective p
  have := finiteExtension f
  have := inseparable (E := Y.functionField) (L := X.functionField) (p := p) h
  obtain ⟨n, dim⟩ := IsPurelyInseparable.finrank_eq_pow Y.functionField X.functionField p
  apply tate_arithmetic (n := n) hd (by omega)
  have hr := euler_add_dual k (bundle f)
  have : (𝟙_ X.Modules).IsQuasicoherent := isQuasicoherent_structureSheaf X
  have he : eulerCharBelow k Y (bundle f).obj 2 = eulerCharBelow k X (𝟙_ X.Modules) 2 :=
    eulerCharBelow_pushforward_of_isAffineHom k f (𝟙_ X.Modules) 2
  have low := Scheme.IsCurveOver.coheight_le_one (X := X) (k := k)
  have : D.sheaf.IsQuasicoherent := by
    rw [← toInvertibleSheaf_obj low]
    infer_instance
  rw [he, bundle_rank, dim, ← eulerCharBelow_congr k i,
    eulerCharBelow_pushforward_of_isAffineHom, eulerCharBelow_sheaf_eq_relativeDegree_add k low,
    eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit X)] at hr
  exact hr

end Curves.Cover
