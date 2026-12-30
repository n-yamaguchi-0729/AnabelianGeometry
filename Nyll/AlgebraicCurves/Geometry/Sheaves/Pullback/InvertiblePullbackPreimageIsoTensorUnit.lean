/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic

public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import StacksFrontier.AlgebraicGeometry.FiniteTrivialize.TargetCover

/-! # Trivializing a line bundle over the fibers of a finite morphism -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.exists_nonempty_pullback_preimage_iso_tensorUnit_of_isFinite
    {Z T : Scheme.{u}} (q : Z ⟶ T) [IsFinite q] {N : Z.Modules} (hN : IsInvertible N) (t : T) :
    ∃ W : T.Opens, t ∈ W ∧
      Nonempty ((Scheme.Modules.pullback (q ⁻¹ᵁ W).ι).obj N ≅ 𝟙_ (q ⁻¹ᵁ W).toScheme.Modules) := by
  have rank := N.isFiniteLocallyFreeOfRank_one_of_locallyTrivial hN.exists_trivialization
  have inv := @Stacks.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one
    Z.toRingedSpace N rank
  obtain ⟨W, mem, trivialization⟩ :=
    @Stacks.Divisors.hasTrivializingTargetCover_of_isFinite Z T q _ N inv t
  refine ⟨W, mem, trivialization.map fun e => ?_⟩
  exact ((restrictFunctorIsoPullback (q ⁻¹ᵁ W).ι).app N).symm ≪≫ e ≪≫
    eqToIso (tensorUnit_eq (X := (q ⁻¹ᵁ W).toScheme)).symm

end AlgebraicGeometry.Scheme.Modules
