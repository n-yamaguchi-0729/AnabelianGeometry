/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.EtaleRestriction
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointDirectSumCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleCoefficientLift

/-!
# Étale cohomology over separably closed fields

Stacks proves vanishing for strictly henselian spectra with abelian
coefficients in the successor universe. Its lifting equivalence transfers
this vanishing to the original coefficient universe.

The strictly henselian vanishing theorem is Stacks Project, Lemma 59.55.1:
https://stacks.math.columbia.edu/tag/03QO.
-/

@[expose] public section

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace EtaleCohomology

attribute [local instance] smallEtaleGrothendieck

/-- Every actual positive-degree cohomology class of an arbitrary abelian
sheaf over a separably closed field vanishes, in every characteristic. -/
theorem fieldSheafCohomology_eq_zero_of_isSepClosed
    (K : Type u) [Field K] [IsSepClosed K]
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (n : ℕ) (c : Sheaf.H.{u} F (n + 1)) : c = 0 := by
  let X := Spec (.of K)
  have : StrictlyHenselianLocalRing K := StrictlyHenselianLocalRing.of_isSepClosed K
  have : HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    hasExt_sheaf_smallEtale_objectUniverse X
  have :=
    (subsingleton_smallEtaleSheafH_ulift_iff X F (n + 1)).mp
      (Stacks.StrictlyHenselian.subsingleton_etaleCohomology_smallEtaleTopology
        K ((sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj F)
        (n + 1) (Nat.succ_pos n))
  exact Subsingleton.elim c 0

end EtaleCohomology
