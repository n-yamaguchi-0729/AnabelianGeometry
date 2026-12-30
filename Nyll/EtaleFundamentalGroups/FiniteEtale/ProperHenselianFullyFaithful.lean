/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.ProperHenselianSections
public import Nyll.SchemeTheory.FiniteEtale.ProperClosedFiberFaithful
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.RingTheory.Henselian

import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianPair
import StacksFrontier.RingTheory.Henselian.Pair.Criteria

/-!
# Closed-fibre equivalence over a henselian local base

Transport the proper henselian-pair comparison through the equivalence
between bundled finite étale schemes and the Stacks category.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.FiniteEtale

/-- The canonical closed-fibre pullback is an equivalence over any henselian local ring. -/
theorem pullback_isEquivalence_closedFiber_of_isProper_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] :
    (FiniteEtale.pullback
      (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))).IsEquivalence := by
  let i := pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let : (finiteEtaleBaseChange i).IsEquivalence :=
    isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianPair
      R (IsLocalRing.maximalIdeal R) (henselianPair_of_henselianRing R
        (IsLocalRing.maximalIdeal R)) f
  change ((equivStacks X).functor ⋙ finiteEtaleBaseChange i ⋙ (equivStacks _).inverse).IsEquivalence
  infer_instance

/-- The canonical finite étale pullback is fully faithful for a proper scheme
over any henselian local ring. -/
def pullbackFullyFaithful_closedFiber_of_isProper_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] :
    (FiniteEtale.pullback
      (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))).FullyFaithful := by
  let i := pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let : (FiniteEtale.pullback i).IsEquivalence :=
    pullback_isEquivalence_closedFiber_of_isProper_of_henselianLocalRing f
  exact Functor.FullyFaithful.ofFullyFaithful (FiniteEtale.pullback i)

end AlgebraicGeometry.FiniteEtale
