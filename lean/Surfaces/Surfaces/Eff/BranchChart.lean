/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PlaneTangent
public import Surfaces.Eff.FactoredCubic
import all Surfaces.Eff.LocalStrictTransform
import Mathlib.Algebra.CharP.Invertible

/-! # Transport the branch and the tangent tests to a local chart -/

public section

open IsLocalRing

namespace Surfaces.Eff
namespace DoublePoint

open QuadraticTransform

universe u

variable {R : Type u} [CommRing R]

local notation "𝔪" => maximalIdeal R

open CategoryTheory

variable {k : Type u} [Field k] [Infinite k] [IsRegularLocalRing R]
    {x y z f a b d r : R}

/-- A chosen equation along a hypothetical infinite singular branch. -/
structure Live (k : Type u) [Field k] (f : R) : Prop where
  dim : ringKrullDim R = 3
  eft : ∃ _ : Algebra k R, Algebra.EssFiniteType k R
  odd : ∃ p : ℕ, Fact p.Prime ∧ CharP k p ∧ 2 < p
  branch : ∃ s : ℕ → StalkClass.{u}, s 0 = Quot.mk _ (.of (Hypersurface f)) ∧
    ∀ j, DoublePointStep k (s (j + 1)) (s j)

omit [Infinite k] [IsRegularLocalRing R] in
theorem Live.two (l : Live k f) : IsUnit (2 : R) := by
  obtain ⟨_,_⟩ := l.eft
  obtain ⟨p,_,_,hp⟩ := l.odd
  have u : IsUnit (2 : k) := (CharP.isUnit_ofNat_iff (Fact.out : p.Prime)).mpr
    (fun dvd ↦ (Nat.le_of_dvd (by decide : 0 < 2) dvd).not_gt hp)
  simpa only [map_ofNat] using u.map (algebraMap k R)

theorem Live.square (l : Live k f) : f ∈ 𝔪 ^ 2 := by
  obtain ⟨s,par,steps⟩ := l.branch
  exact ((steps 0).parent_order l.dim par).1

omit [IsRegularLocalRing R] in
theorem Live.normal (l : Live k f) :
    IsDomain (Hypersurface f) ∧ IsIntegrallyClosed (Hypersurface f) ∧
    ringKrullDim (Hypersurface f) = 2 := by
  obtain ⟨s,par,steps⟩ := l.branch
  obtain ⟨A, _, _, _, _, hA, two, _⟩ := (steps 0).chart
  obtain ⟨e⟩ := stalk_class_iso (R := .of (Hypersurface f)) (T := A) (par.symm.trans hA)
  exact ⟨Function.Injective.isDomain e e.injective, IsIntegrallyClosed.of_equiv e.symm,
    (ringKrullDim_eq_of_ringEquiv e).trans two⟩

theorem Live.bound (l : Live k f) :
    ∃ N : ℕ, ∀ x ∈ 𝔪, ∀ j, Tail x f j → j < N := by
  obtain ⟨s,par,steps⟩ := l.branch
  obtain ⟨_,_⟩ := l.eft
  obtain ⟨p,_,_,_⟩ := l.odd
  obtain ⟨_,_,dim⟩ := l.normal
  have nz : f ≠ 0 := fun h ↦ ((steps 0).parent_order l.dim par).2 (h.symm ▸ zero_mem _)
  exact bounded_tail k p nz dim

theorem Live.no (l : Live k f) : ∀ w, ¬ Transverse w f := by
  obtain ⟨s,par,steps⟩ := l.branch
  exact fun _ ↦ no_transverse s steps l.dim par l.bound

theorem Live.line (l : Live k f) : DoubleLine f := by
  obtain ⟨s,par,steps⟩ := l.branch
  exact double_line_of_branch s steps l.dim par l.two l.bound

/-- The local equations and tangent data on a chart with specified ratios. -/
structure Lift (k : Type u) [Field k] (x y z f : R) {T : Type u} [CommRing T]
    [IsRegularLocalRing T] (g : R →+* T) (U V t : T) : Prop where
  live : Live k t
  scale : Scales g x
  mx : g x ∈ maximalIdeal T
  px : g x ∉ maximalIdeal T ^ 2
  eq : g f = g x ^ 2 * t
  hu : g x * U = g y
  hv : g x * V = g z
  div : ∀ (n : ℕ) {r : R}, r ∈ 𝔪 ^ n → g x ^ n ∣ g r
  gen : U ∈ maximalIdeal T → V ∈ maximalIdeal T → Ideal.span {g x,U,V} = maximalIdeal T
  ind : V ∈ maximalIdeal T → V ∉ Ideal.span {g x} ⊔ maximalIdeal T ^ 2
  test : V ∈ maximalIdeal T → ∀ a b c d : R,
    g a + g b * U + g c * U ^ 2 + g d * U ^ 3 ∈ Ideal.span {g x,V} ⊔ maximalIdeal T ^ 2 →
    g b + 2 * g c * U + 3 * g d * U ^ 2 ∈ maximalIdeal T

@[expose] def HasLift (k : Type u) [Field k] (x y z f : R) : Prop :=
  ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T)
    (g : R →+* T) (U V t : T), Lift k x y z f g U V t

set_option maxHeartbeats 1000000 in
-- This transports both the localized chart equation and the two tangent tests.
set_option synthInstance.maxHeartbeats 100000 in
omit [Infinite k] in
theorem Live.lift (l : Live k f) (gen : Ideal.span {x,y,z} = 𝔪)
    (s : ℕ → StalkClass.{u}) (steps : ∀ j, DoublePointStep k (s (j + 1)) (s j))
    (chart : OnChart x f (s 0)) : HasLift k x y z f := by
  obtain ⟨P,mx,hit,w,_,eq,cl⟩ := chart
  have hx : x ∈ 𝔪 := gen ▸ Ideal.subset_span (by simp)
  have param := chart_parameter hx P hit
  obtain ⟨reg,dim,mem,px⟩ := regular_chart l.dim hx param P mx hit
  obtain ⟨u,v,hu,hv,mono⟩ := chart_ratios gen
  let T := Localization.AtPrime P.asIdeal
  let i := algebraMap R (Chart x)
  let L := algebraMap (Chart x) T
  let g := L.comp i
  obtain ⟨_,_⟩ := l.eft
  have child : Live k (L w) :=
    ⟨dim, chart_essFiniteType l.dim hx param P, l.odd, s, cl, steps⟩
  refine ⟨T, inferInstance, reg, g, L u, L v, L w, child, scales_chart x P, mem, px,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change L (i f) = L (i x) ^ 2 * L w
    rw [← map_pow, ← map_mul]; exact congrArg L eq
  · exact (map_mul L _ _).symm.trans (congrArg L hu)
  · exact (map_mul L _ _).symm.trans (congrArg L hv)
  · intro n r hr
    have m := Ideal.mem_map_of_mem i hr
    rw [Ideal.map_pow, show (𝔪).map i = Ideal.span {i x} from
      Ideal.map_algebraMap_affineBlowup (S := Localization.Away x) hx,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at m
    change L (i x) ^ n ∣ L (i r)
    rw [← map_pow]; exact map_dvd L m
  · intro mu mv
    have origin := chart_origin hx P hit mono
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff T P.asIdeal u).mp mu)
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff T P.asIdeal v).mp mv)
    have he := congrArg (Ideal.map L) origin
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_pair] at he
    exact he.trans (IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal T)
  · intro mv
    exact (tangent_tests l.dim gen P hit hu hv
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff T P.asIdeal v).mp mv)).1
  · intro mv
    exact (tangent_tests l.dim gen P hit hu hv
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff T P.asIdeal v).mp mv)).2

theorem Live.charts (l : Live k f) (gen : Ideal.span {x,y,z} = 𝔪) :
    HasLift k x y z f ∨ HasLift k y x z f ∨ HasLift k z x y f := by
  obtain ⟨s,par,steps⟩ := l.branch
  have aux := fun {a b c : R} (g : Ideal.span {a,b,c} = 𝔪) ↦
    l.lift g (fun j ↦ s (j+1)) (fun j ↦ steps (j+1))
  exact ((steps 0).charts l.dim par gen).imp (aux gen)
    (Or.imp (aux (swap_gen gen)) (aux (cycle_gen (cycle_gen gen))))

end DoublePoint
end Surfaces.Eff
