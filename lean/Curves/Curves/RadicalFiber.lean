/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import Mathlib.Algebra.CharP.Lemmas

/-! # Thickened fiber of a radical extension -/

@[expose] public section
noncomputable section

universe u

namespace Curves.Radical

open Polynomial AdjoinRoot
open scoped TensorProduct

variable {K : Type u} [Field K]

def translate (b : K) (n : ℕ) : AdjoinRoot ((X - C b) ^ n) ≃ₐ[K] AdjoinRoot ((X : K[X]) ^ n) := by
  let f := (X - C b) ^ n
  let g := (X : K[X]) ^ n
  have hf : (root f - algebraMap K (AdjoinRoot f) b) ^ n = 0 := by
    have h : aeval (root f) ((X - C b) ^ n) = 0 := (aeval_eq f).trans mk_self
    rwa [map_pow, map_sub, aeval_X, aeval_C] at h
  have hg : root g ^ n = 0 := by
    have h : aeval (root g) (X ^ n) = 0 := (aeval_eq g).trans mk_self
    rwa [map_pow, aeval_X] at h
  let r := liftAlgHom f (Algebra.ofId K (AdjoinRoot g))
    (root g + algebraMap K _ b) (by
      rw [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
      change (root g + _ - algebraMap K _ b) ^ n = _
      rwa [add_sub_cancel_right])
  let s := liftAlgHom g (Algebra.ofId K (AdjoinRoot f))
    (root f - algebraMap K _ b) (by rw [eval₂_pow, eval₂_X]; exact hf)
  refine AlgEquiv.ofAlgHom r s (algHom_ext ?_) (algHom_ext ?_)
  · change r (s (root g)) = root g
    rw [show s (root g) = _ from liftAlgHom_root _ _ _ _, map_sub, r.commutes,
      show r (root f) = _ from liftAlgHom_root _ _ _ _, add_sub_cancel_right]
  · change s (r (root f)) = root f
    rw [show r (root f) = _ from liftAlgHom_root _ _ _ _, map_add, s.commutes,
      show s (root g) = _ from liftAlgHom_root _ _ _ _, sub_add_cancel]

def radicalFiber {k : Type u} [Field k] [Algebra k K] (p : ℕ) [ExpChar K p]
    {a : k} {b : K} (h : b ^ p = algebraMap k K a) :
    K ⊗[k] AdjoinRoot (X ^ p - C a) ≃ₐ[K] AdjoinRoot ((X : K[X]) ^ p) := by
  refine (algebraTensorAlgEquiv K _).trans ((algEquivOfEq K _ _ ?_).trans (translate b p))
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, sub_pow_expChar, ← map_pow, h]

end Curves.Radical
