/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDualTensor

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRigidify

/-! # Rigidification of a tensor product with a pullback -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

private noncomputable def cancelTwist {P : Scheme.{u}} {A B : P.Modules}
    (eval : A ⊗ B ≅ 𝟙_ P.Modules) (L M : P.Modules) :
    (A ⊗ L) ⊗ (B ⊗ M) ≅ L ⊗ M :=
  (⟨tensorμ A L B M, tensorδ A L B M, tensorμ_tensorδ A L B M,
    tensorδ_tensorμ A L B M⟩ : (A ⊗ L) ⊗ (B ⊗ M) ≅ (A ⊗ B) ⊗ (L ⊗ M)) ≪≫
    (eval ⊗ᵢ Iso.refl _) ≪≫ λ_ _

theorem IsInvertible.nonempty_rigidify_pullback_tensor_iso
    {T P : Scheme.{u}} {σ : T ⟶ P} {q : P ⟶ T} (hσq : σ ≫ q = 𝟙 T)
    {N : T.Modules} (hN : Scheme.Modules.IsInvertible N)
    {L : P.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Nonempty (Scheme.Modules.rigidify σ q ((Scheme.Modules.pullback q).obj N ⊗ L) ≅
      Scheme.Modules.rigidify σ q L) := by
  obtain ⟨pair⟩ := hN.dual.2
  obtain ⟨expand⟩ := IsInvertible.dual_tensor hN (hL.pullback σ)
  let along := pullbackTensorObjIso σ ((Scheme.Modules.pullback q).obj N) L ≪≫
    (sectionFactorIso hσq N ⊗ᵢ Iso.refl _)
  let factor := (Scheme.Modules.pullback q).mapIso (dualMapIso along ≪≫ expand) ≪≫
    pullbackTensorObjIso q (Scheme.Modules.tensorDual N) _
  let eval := (pullbackTensorObjIso q N (Scheme.Modules.tensorDual N)).symm ≪≫
    (Scheme.Modules.pullback q).mapIso pair ≪≫ pullbackUnitIso q
  exact ⟨(tensorLeft _).mapIso factor ≪≫ cancelTwist eval L _⟩

end AlgebraicGeometry.Scheme.Modules
