/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.UniversalHomeomorphism
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

/-!
# Descent over a purely inseparable extension

The second pullback projection is a universal homeomorphism, so Tag 0BQN
gives an equivalence without passing through affine charts or finite stages.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory Limits
namespace AlgebraicGeometry.FiniteEtale

/-- Purely inseparable constant extensions induce an equivalence on the
canonical finite étale categories of arbitrary schemes. -/
theorem pullback_isEquivalence_of_purelyInseparable_constant_extension
    (k L : Type u) [Field k] [Field L] [Algebra k L] [IsPurelyInseparable k L]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    (FiniteEtale.pullback (Limits.pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)).IsEquivalence := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have h := isEquivalence_finiteEtaleBaseChange_isIso_comp
    (Limits.pullbackSymmetry i f).hom (Limits.pullback.fst f i)
    (finiteEtaleBaseChange_pullbackFst_specMap_algebraMap_isEquivalence k L f)
  rw [Limits.pullbackSymmetry_hom_comp_fst] at h
  change ((equivStacks X).functor ⋙ finiteEtaleBaseChange (Limits.pullback.snd i f) ⋙
    (equivStacks _).inverse).IsEquivalence
  infer_instance

end AlgebraicGeometry.FiniteEtale
