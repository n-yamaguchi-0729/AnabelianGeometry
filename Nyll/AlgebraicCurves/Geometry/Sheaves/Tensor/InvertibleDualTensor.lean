/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

public import StacksFrontier.AlgebraicGeometry.CartierConormal.TensorInverseUniqueness

/-! # Comparing tensor inverses with the sheaf dual -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.dualIsoOfPairing {X : Scheme.{u}} {L D : X.Modules}
    (hL : IsInvertible L) (pair : L ⊗ D ≅ 𝟙_ X.Modules) :
    Nonempty (Modules.tensorDual L ≅ D) := by
  obtain ⟨ev⟩ := hL.dual.2
  let a : Stacks.TensorPowers.TensorInverse L :=
    ⟨Modules.tensorDual L, ev, β_ _ _ ≪≫ ev⟩
  let b : Stacks.TensorPowers.TensorInverse L := ⟨D, pair, β_ _ _ ≪≫ pair⟩
  exact ⟨Stacks.CartierConormal.TensorInverse.invIso a b⟩

theorem IsInvertible.dual_tensor {X : Scheme.{u}} {L M : X.Modules}
    (hL : IsInvertible L) (hM : IsInvertible M) :
    Nonempty (Modules.tensorDual (L ⊗ M) ≅ Modules.tensorDual L ⊗ Modules.tensorDual M) := by
  obtain ⟨p⟩ := hL.dual.2
  obtain ⟨q⟩ := hM.dual.2
  let swap : (L ⊗ M) ⊗ (Modules.tensorDual L ⊗ Modules.tensorDual M) ≅
      (L ⊗ Modules.tensorDual L) ⊗ (M ⊗ Modules.tensorDual M) :=
    ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  exact (hL.tensor hM).dualIsoOfPairing (swap ≪≫ (p ⊗ᵢ q) ≪≫ λ_ _)

end AlgebraicGeometry.Scheme.Modules
