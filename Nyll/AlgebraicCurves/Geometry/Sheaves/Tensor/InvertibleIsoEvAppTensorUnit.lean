/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.MonoidalClosedIsoEvAppIsoCurryBraidingEv
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

/-! # Tensor equivalences, evaluation and biduality of a line bundle -/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.isIso_ev_app_and_isIso_curry_braiding_ev
    {X : Scheme.{u}} {L : X.Modules} (hL : IsInvertible L) :
    (∀ F : X.Modules, IsIso ((ihom.ev L).app F)) ∧
      IsIso (MonoidalClosed.curry
        ((β_ (Modules.tensorDual L) L).hom ≫ (ihom.ev L).app (𝟙_ X.Modules))) := by
  obtain ⟨pair⟩ := hL.dual.2
  exact MonoidalClosed.isIso_ev_app_and_isIso_curry_braiding_ev_of_tensor_iso_unit pair

theorem IsInvertible.isIso_ev_app_tensorUnit
    {Y : Scheme.{u}} {X : Y.Modules} (hX : IsInvertible X) :
    IsIso ((ihom.ev X).app (𝟙_ Y.Modules)) :=
  hX.isIso_ev_app_and_isIso_curry_braiding_ev.1 _

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_IsInvertible_isIso_ev_app_tensorUnit
namespace AlgebraicGeometry.Scheme.Modules.CoevAux

open _root_.AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}}

/-- The explicit inverse on objects is needed when transporting finite modules. -/
noncomputable def tensorRightEquivalence {Z Z' : Y.Modules}
    (i : Z' ⊗ Z ≅ 𝟙_ Y.Modules) (j : Z ⊗ Z' ≅ 𝟙_ Y.Modules) : Y.Modules ≌ Y.Modules :=
  let t := tensoringLeft Y.Modules
  let left := CategoryTheory.Equivalence.mk (tensorLeft Z) (tensorLeft Z')
    ((leftUnitorNatIso Y.Modules).symm ≪≫ (t.mapIso i).symm ≪≫ tensorLeftTensor Z' Z)
    ((tensorLeftTensor Z Z').symm ≪≫ t.mapIso j ≪≫ leftUnitorNatIso Y.Modules)
  (left.changeFunctor (BraidedCategory.tensorLeftIsoTensorRight Z)).changeInverse
    (BraidedCategory.tensorLeftIsoTensorRight Z')

theorem isEquivalence_tensorRight {Z : Y.Modules} (hZ : IsInvertible Z) :
    (tensorRight Z).IsEquivalence := by
  obtain ⟨p⟩ := hZ.dual.2
  let t : Stacks.TensorPowers.TensorInverse Z := ⟨_, p, β_ _ _ ≪≫ p⟩
  have : (tensorLeft Z).IsEquivalence := t.isEquivalence_tensorLeft
  exact Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight Z)

theorem whiskerRight_eq_zero_iff {L M Z : Y.Modules} (hZ : IsInvertible Z) (f : L ⟶ M) :
    f ▷ Z = 0 ↔ f = 0 := by
  have : (tensorRight Z).IsEquivalence := isEquivalence_tensorRight hZ
  change (tensorRight Z).map f = 0 ↔ f = 0
  rw [← (tensorRight Z).map_zero L M]
  exact (tensorRight Z).map_injective.eq_iff

end AlgebraicGeometry.Scheme.Modules.CoevAux
end Scheme_Modules_IsInvertible_isIso_ev_app_tensorUnit
end AlgebraicCurves.Geometry.Sheaves.Proofs
