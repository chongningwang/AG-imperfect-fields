/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.DivisorialDefect
public import Surfaces.Eff.Boundary
import all Surfaces.Geonormal.NonnormalCases
import Surfaces.Eff.Intersection
public import Surfaces.Red.Intersection.PrimeSupport
import all Surfaces.Geonormal.DivisorialDefect

/-! # The second boundary ray and Corollary 7.2 -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {i j : CodimensionOnePoint X}

/-- A supporting divisor separates the ray of j from the ray of i.
The numerical conditions are expressed on X after clearing denominators. -/
def SupportedRay (h : RegularSurface k X) (i j : CodimensionOnePoint X) : Prop :=
  ∃ L, (∀ a, 0 ≤ row h a L) ∧ 0 < row h i L ∧ row h j L = 0

theorem SupportedRay.distinct (ray : SupportedRay h i j) : i ≠ j := by
  obtain ⟨L, -, pos, zero⟩ := ray
  rintro rfl
  exact pos.ne' zero

/-- A positive-square prime cannot span this boundary ray. A positive
multiple of nJ − I or its negative is effective by Riemann–Roch.
The first has negative degree against L and the second against J. -/
theorem SupportedRay.nonpos (ray : SupportedRay h i j) (nn : Nonnormal h ω)
    (neg : h.entry i i < 0) : h.entry j j ≤ 0 := by
  by_contra! pos
  have cross := (h.entry_facts ray.distinct).2
  obtain ⟨L, nef, left, right⟩ := ray
  let n := 2 * h.entry i j - h.entry i i + 1
  have hn : 1 ≤ n := by unfold n; omega
  let D := n • primeDiv j - primeDiv i
  have dj : h.entry i j - h.entry i i < h.pairing D (primeDiv j) := by
    rw [h.pairing_comm]
    change _ < row h j D
    simp only [D, map_sub, map_zsmul, smul_eq_mul, row_prime, h.entry_comm j i]
    have bound := mul_le_mul_of_nonneg_left (show 1 ≤ h.entry j j by omega) (show 0 ≤ n by omega)
    unfold n at *
    omega
  have di : h.pairing D (primeDiv i) = n * h.entry i j - h.entry i i := by
    rw [h.pairing_comm]
    change row h i D = _
    simp only [D, map_sub, map_zsmul, smul_eq_mul, row_prime]
  have big : 0 < h.pairing D D := by
    change 0 < h.pairing D (n • primeDiv j - primeDiv i)
    rw [map_sub, map_zsmul, smul_eq_mul, di]
    nlinarith [mul_lt_mul_of_pos_left dj (show 0 < n by omega),
      mul_le_mul_of_nonpos_right hn neg.le]
  have dual : SerreRanks k (h.line 0) := by
    rw [h.line_zero, ← nn.picard _ nn.numerical]
    exact h.serreRanks nn.canonical
  obtain ⟨m, hm, good⟩ := h.positive_multiple h.cohomologyBounds dual big
  obtain ⟨E, eff, eq | eq⟩ := h.effective_or_dual dual (m • D) good
  · have le := pair_nonneg h eff nef
    have dl : h.pairing D L < 0 := by
      rw [h.pairing_comm]
      simp only [D, map_sub, map_zsmul, h.pairing_comm L]
      change n * row h j L - row h i L < 0
      rw [right, mul_zero]
      omega
    rw [h.pairing_congr eq, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at le
    exact (mul_neg_of_pos_of_neg hm dl).not_ge le
  · have le := pair_nonneg h (B := primeDiv j) eff fun a ↦ by
      rw [row_prime]
      by_cases e : a = j
      · exact e.symm ▸ pos.le
      exact (h.entry_facts e).2
    rw [h.pairing_congr eq, zero_sub, map_neg, LinearMap.neg_apply,
      map_zsmul, LinearMap.smul_apply, smul_eq_mul] at le
    exact (neg_neg_of_pos (mul_pos hm (by omega : 0 < h.pairing D (primeDiv j)))).not_ge le

theorem SupportedRay.negative (ray : SupportedRay h i j) (nn : Nonnormal h ω)
    (ani : AnisotropicCase h) (neg : h.entry i i < 0) : h.entry j j < 0 := by
  refine lt_of_le_of_ne (ray.nonpos nn neg) fun zero ↦ ?_
  have rad := ani.2.1 (primeDiv j) ((row_prime h j j).trans zero)
  obtain ⟨H, -, pos⟩ := ample_divisor h
  have bad := pos j
  change 0 < h.pairing (primeDiv j) H at bad
  rw [rad] at bad
  exact (lt_irrefl (0 : ℤ)) bad

/-- The part of Lemma 2.4 needed to test normality after contraction. -/
structure CurveContraction (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (i : CodimensionOnePoint X) where
  W : Scheme.{u}
  [over : W.Over (Spec (.of k))]
  [integral : IsIntegral W]
  [normal : IsNormalScheme W]
  [proper : IsProper (W ↘ Spec (.of k))]
  π : X ⟶ W
  modification : IsModification π
  base : π ≫ W ↘ Spec (.of k) = X ↘ Spec (.of k)
  contracted : IsClosed {π (i : X)}
  away : ∃ U : X.Opens, (∀ x : X, x ∉ (prime i).support → x ∈ U) ∧
    IsOpenImmersion (U.ι ≫ π)

attribute [instance] CurveContraction.over CurveContraction.integral CurveContraction.normal
  CurveContraction.proper

/-- Geometric normality restricts to open subschemes. -/
theorem normal_open {Y W : Scheme.{u}} (g : Y ⟶ W) [IsOpenImmersion g]
    (f : W ⟶ Spec (.of k)) (n : geometrically IsNormalScheme f) :
    geometrically IsNormalScheme (g ≫ f) := by
  intro K field a Z fst snd sq
  have := pullback_of_geometrically n K a
  have s := sq.of_bot' (IsPullback.of_hasPullback f a)
  have := MorphismProperty.of_isPullback (P := @IsOpenImmersion) s inferInstance
  exact IsNormalScheme.of_isOpenImmersion (Y := pullback f a)
    ((IsPullback.of_hasPullback f a).lift (fst ≫ g) snd ((Category.assoc ..).trans sq.w))

theorem CurveContraction.only (c : CurveContraction k i) (n : GeomNormal k c.W)
    (d : DefectAt k j) : i = j := by
  by_contra ne
  obtain ⟨U, mem, openMap⟩ := c.away
  apply d U (mem j (fun inside ↦ ne ((prime_contains j i).mp inside).symm))
  rw [← c.base, ← Category.assoc]
  exact normal_open _ _ n

def CurveContraction.bad (c : CurveContraction k i) (neg : h.entry i i < 0)
    (fail : ¬ GeomNormal k c.W) : BadContraction h :=
  ⟨i, neg, c.W, c.over, c.integral, c.normal, isNoetherian_of_finiteType (c.W ↘ Spec (.of k)),
    c.proper, c.π, c.modification, c.base, c.contracted, fail, c.away⟩

/-- Contracting negative curves and realizing the second boundary ray are
the two geometric inputs. Neither prescribes normality of a target. -/
structure ContractionInputs (h : RegularSurface k X) : Prop where
  contract : ∀ i, h.entry i i < 0 → Nonempty (CurveContraction k i)
  cone : ∀ i, h.entry i i < 0 → DefectAt k i →
    (∀ j, DefectAt k j → i = j) → ∃ j, SupportedRay h i j

variable {p : ℕ} [CharP k p]

/-- Lemma 7.1. If the first target is geometrically normal, the unique
divisorial defect survives the contraction of the second curve. -/
theorem second_curve (large : 7 ≤ p) (nn : Nonnormal h ω) (ani : AnisotropicCase h)
    (I : ContractionInputs h) (neg : h.entry i i < 0)
    (c : CurveContraction k i) (n : GeomNormal k c.W) :
    ∃ b : BadContraction h, i ≠ b.i := by
  obtain ⟨a, d⟩ := nn.exists_defect (by omega : 1 < p)
  obtain rfl := c.only n d
  obtain ⟨j, ray⟩ := I.cone i neg d (fun _ ↦ c.only n)
  have jneg := ray.negative nn ani neg
  obtain ⟨b⟩ := I.contract j jneg
  have bad : ¬ GeomNormal k b.W := fun good ↦ ray.distinct (b.only good d).symm
  exact ⟨b.bad jneg bad, ray.distinct⟩

/-- Corollary 7.2. Choose a contraction preserving geometric nonnormality. -/
theorem corollary_7_2 (large : 7 ≤ p) (nn : Nonnormal h ω) (ani : AnisotropicCase h)
    (I : ContractionInputs h) : Nonempty (BadContraction h) := by
  obtain ⟨i, neg⟩ := ani.2.2
  obtain ⟨c⟩ := I.contract i neg
  by_cases n : GeomNormal k c.W
  · obtain ⟨b, -⟩ := second_curve large nn ani I neg c n
    exact ⟨b⟩
  exact ⟨c.bad neg n⟩

end Surfaces.Geonormal
