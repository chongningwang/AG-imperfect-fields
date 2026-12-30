/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BranchChart

/-! # Normality and tangency at the selected root -/

public section

open IsLocalRing

namespace Surfaces.Eff
namespace DoublePoint

open QuadraticTransform

universe u

variable {R : Type u} [CommRing R]

local notation "𝔪" => maximalIdeal R

variable {k : Type u} [Field k] [Infinite k] [IsRegularLocalRing R]
    {x y z f a b d r : R}

variable {T : Type u} [CommRing T] [IsRegularLocalRing T] {g : R →+* T} {U V t : T}

local notation "𝔫" => maximalIdeal T

omit [Infinite k] in
theorem Lift.nz (h : Lift k x y z f g U V t) : g x ≠ 0 :=
  fun e ↦ h.px (e.symm ▸ zero_mem _)

omit [Infinite k] in
theorem Lift.divide (h : Lift k x y z f g U V t) {w : T} (eq : g f = g x ^ 2 * w) :
    t = w := mul_left_cancel₀ (pow_ne_zero 2 h.nz) (h.eq.symm.trans eq)

theorem Live.xy (l : Live k f) (gen : Ideal.span {x,y,z} = 𝔪) (ua : IsUnit a)
    (m : f - a * z ^ 2 ∈ 𝔪 ^ 3) : HasLift k x y z f ∨ HasLift k y x z f := by
  rcases l.charts gen with ok | ok | ⟨T,_,_,g,U,V,t,h⟩
  · exact .inl ok
  · exact .inr ok
  obtain ⟨w,hw⟩ := h.div 3 m
  rw [map_sub, map_mul, map_pow, h.eq] at hw
  have eq : t = g a + g z * w := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h.nz)
    linear_combination hw
  have mt : t ∈ maximalIdeal T := Ideal.pow_le_self (by decide : 2 ≠ 0) h.live.square
  exact False.elim ((mem_maximalIdeal _).mp mt
    (eq.symm ▸ unit_add_small (ua.map g) ((maximalIdeal T).mul_mem_right w h.mx)))

theorem Lift.root (h : Lift k x y z f g U V t) {H : T}
    (ua : IsUnit a) (form : t = g a * V ^ 2 + g x * H) :
    V ∈ 𝔫 ∧ H ∈ 𝔫 ∧ H ∈ Ideal.span {g x,V} ⊔ 𝔫 ^ 2 := by
  have mt : t ∈ 𝔫 := Ideal.pow_le_self (by decide : 2 ≠ 0) h.live.square
  have mv : V ∈ 𝔫 := by
    apply Ideal.IsPrime.mem_of_pow_mem inferInstance 2
    apply ((𝔫).unit_mul_mem_iff_mem (ua.map g)).mp
    simpa [form] using sub_mem mt ((𝔫).mul_mem_right H h.mx)
  have mh : H ∈ 𝔫 := by
    apply mul_sq_cancel h.px
    simpa [form] using sub_mem h.live.square
      ((𝔫 ^ 2 : Ideal T).mul_mem_left (g a) (Ideal.pow_mem_pow mv 2))
  obtain ⟨w,gen⟩ := extend_pair h.live.dim h.mx h.px mv (h.ind mv)
  exact ⟨mv, mh, (split_line h.live.two h.live.no gen (ua.map g) mh form).1⟩

/-- Normality at the actual child rules out a vanishing cubic. In its
coordinate ring x² dividing v² would imply x divides v. -/
theorem Lift.nondiv (h : Lift k x y z f g U V t) {H : T}
    (ua : IsUnit a) (form : t = g a * V ^ 2 + g x * H) : ¬ g x ∣ H := by
  obtain ⟨mv,_,_⟩ := h.root ua form
  rintro ⟨w,rfl⟩
  obtain ⟨dom,norm,_⟩ := h.live.normal
  let q := Ideal.Quotient.mk (Ideal.span {t})
  have zero : q t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have e : q (g a) * q V ^ 2 + q (g x) * (q (g x) * q w) = 0 := by
    simpa only [form, map_add, map_mul, map_pow] using zero
  obtain ⟨i,hi⟩ := ((ua.map g).map q).exists_right_inv
  have dv : q (g x) ^ 2 ∣ q V ^ 2 := by
    refine ⟨-(q w * i), ?_⟩
    linear_combination i * e - q V ^ 2 * hi
  obtain ⟨b,hb⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dv
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
  have m : V - g x * r ∈ Ideal.span {t} :=
    Ideal.Quotient.eq.mp (hb.trans (map_mul q _ _).symm)
  apply h.ind mv
  exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right (g x) r),
    _, (Ideal.span_singleton_le_iff_mem _).mpr h.live.square m, by ring⟩

theorem Lift.first (h : Lift k x y z f g U V t) (ua : IsUnit a)
    (m : f - a * z ^ 2 ∈ 𝔪 ^ 3) : (∃ w, Persistent w t) ∨ Triple (g x) t := by
  obtain ⟨H,hw⟩ := h.div 3 m
  rw [map_sub, map_mul, map_pow, ← h.hv] at hw
  have form : t = g a * V ^ 2 + g x * H := by
    apply h.divide
    linear_combination hw
  obtain ⟨mv,mh,_⟩ := h.root ua form
  obtain ⟨w,gen⟩ := extend_pair h.live.dim h.mx h.px mv (h.ind mv)
  obtain ⟨s,r,g',mr,eq⟩ := (split_line h.live.two h.live.no gen (ua.map g) mh form).2
  exact factored_cases h.live.two g' (ua.map g) mr eq

theorem Live.nonzero (l : Live k f) (gen : Ideal.span {x,y,z} = 𝔪) (ua : IsUnit a) :
    f - a * z ^ 2 ∉ 𝔪 ^ 4 := by
  intro m
  have aux {p q : R} (ch : HasLift k p q z f) : False := by
    obtain ⟨T,_,_,g,U,V,t,h⟩ := ch
    obtain ⟨w,hw⟩ := h.div 4 m
    rw [map_sub, map_mul, map_pow, ← h.hv] at hw
    apply h.nondiv ua (H := g p * w) ?_ (dvd_mul_right _ _)
    apply h.divide
    linear_combination hw
  exact (l.xy gen ua (Ideal.pow_le_pow_right (by decide : 3 ≤ 4) m)).elim aux aux

end DoublePoint
end Surfaces.Eff
