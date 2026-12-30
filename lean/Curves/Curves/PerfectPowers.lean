/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.PowerGenerators
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-! # Relative Frobenius preserves genus over perfect constants -/

@[expose] public section

open TauCeti IntermediateField

namespace Curves

variable (k E : Type*) [Field k] [Field E] [Algebra k E] [PerfectField k]
  (p : ℕ) [Fact p.Prime] [CharP k p]

theorem perfect_power_genus : genus k (relativePowers k E p) = genus k E := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  let L := relativePowers k E p
  let f := (frobenius E p).codRestrict L (fun x ↦ subset_adjoin _ _ (Set.mem_range_self x))
  have hi : Function.Injective f := fun _ _ he ↦ (frobenius E p).injective
    (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    suffices ∃ y, frobenius E p y = x from by
      obtain ⟨y, hy⟩ := this
      exact ⟨y, Subtype.ext hy⟩
    change x ∈ adjoin k (Set.range fun b : E ↦ b ^ p) at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem a ha => exact ha
    | algebraMap c =>
      obtain ⟨d, rfl⟩ := (frobeniusEquiv k p).surjective c
      exact ⟨algebraMap k E d, (map_pow _ d p).symm⟩
    | add _ _ _ _ h₁ h₂ => exact (frobenius E p).range.add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact (frobenius E p).range.mul_mem h₁ h₂
    | inv _ _ h =>
      obtain ⟨b, rfl⟩ := h
      exact ⟨b⁻¹, map_inv₀ _ _⟩
  let i := RingEquiv.ofBijective f ⟨hi, hs⟩
  exact genus_eq_of_ringEquiv (frobeniusEquiv k p) i
    (fun c ↦ Subtype.ext (map_pow (algebraMap k E) c p).symm)

end Curves
