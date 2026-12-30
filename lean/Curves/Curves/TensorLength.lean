/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ParameterImage
public import Curves.GenericLength

/-! # Length of a generically nonreduced constant extension -/

@[expose] public section
noncomputable section

open CategoryTheory IntermediateField Module
open scoped TensorProduct IntermediateField

universe u

namespace Curves.GenericLength

variable {A : CommRingCat.{u}} [IsLocalRing A] {D E F : Type u} [Field D] [Field E] [Field F]
  (s : A →+* D) (r : D →+* E) (u : E →+* F)
  (hs : Function.Surjective s) (hn : let _ := r.toAlgebra; FiniteDimensional D E)

include hs hn in
theorem length_of_composite {L : Type u} [Field L] (a : L →+* A)
    (ha : 0 < @finrank L A _ _ a.toAlgebra.toModule)
    (hu : 0 < @finrank E F _ _ u.toAlgebra.toModule)
    (he : @finrank L F _ _ ((u.comp (r.comp s)).comp a).toAlgebra.toModule =
      @finrank L A _ _ a.toAlgebra.toModule * @finrank E F _ _ u.toAlgebra.toModule) :
    @ENat.toNat (length A A) = @finrank D E _ _ r.toAlgebra.toModule := by
  let _ := a.toAlgebra
  let _ := s.toAlgebra
  let _ := r.toAlgebra
  let _ := u.toAlgebra
  let _ := (r.comp s).toAlgebra
  let _ := ((r.comp s).comp a).toAlgebra
  let _ := ((u.comp (r.comp s)).comp a).toAlgebra
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower L A E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower L E F := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional L A := Module.finite_of_finrank_pos ha
  have : FiniteDimensional D E := hn
  exact length_eq_degree L A D E F hs hu he

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra k F]
  (i : CommRingCat.of F ⟶ A) (b : CommRingCat.of K ⟶ A)
  (sq : IsPushout (CommRingCat.ofHom (algebraMap k F)) (CommRingCat.ofHom (algebraMap k K)) i b)
  (σ : K ≃+* k) {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))
  (hd : @finrank E F _ _ u.toAlgebra.toModule = p ^ e)
  (hi : ∀ x : F, u (r (s (i x))) = x ^ p ^ e)
  (hb : ∀ c : K, u (r (s (b c))) = algebraMap k F (σ c))

include hs hn sq hK hd hi hb in
theorem tensor_length (hF : TauCeti.IsFunctionField k F) :
    (length A A).toNat = @finrank D E _ _ r.toAlgebra.toModule := by
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  have := hF.finiteDimensional_adjoin ht
  have := expChar_of_injective_algebraMap (algebraMap k F).injective p
  have hf := parameter_field k K ht hK
  have ha := parameter_rank k K t i b sq
  have he := parameter_degree k K t i b sq (u.comp (r.comp s)) σ hi hb ht hf
  let _ : Field (k⟮t⟯ ⊗[k] K) := IsField.toField hf
  refine length_of_composite s r u hs hn (L := k⟮t⟯ ⊗[k] K)
    (parameterMap k K t i b sq).hom ?_ ?_ ?_
  · exact ha.symm ▸ finrank_pos
  · exact hd.symm ▸ pow_pos (expChar_pos k p) e
  · exact he.trans (by rw [ha, hd, mul_comm])

end Curves.GenericLength
