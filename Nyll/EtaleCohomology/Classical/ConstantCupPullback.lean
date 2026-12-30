/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.CupProduct
public import Nyll.EtaleCohomology.Classical.CupPullback
public import Nyll.EtaleCohomology.Classical.Etale
public import Nyll.EtaleCohomology.Classical.ModuleCohomology
public import Nyll.EtaleCohomology.Classical.PullbackCohomology
public import Nyll.EtaleCohomology.Frobenius.Cohomology
public import Nyll.EtaleCohomology.Sites.ConstantPullback
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Constant cup and the canonical geometric pullback

The existing cup pullback theorem is a theorem for arbitrary second
coefficients. Postcomposing with the canonical constant-sheaf isomorphism
identifies both output coefficients and proves multiplicativity for the
actual constant-coefficient pullback. The identity Ext class supplies its
unit calculation.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian

namespace EtaleCohomology

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]

/-- Actual constant-coefficient pullback preserves native cup products. -/
theorem etaleConstantCohomologyPullbackMap_cup
    (a b c : ℕ) (h : a + b = c)
    (x : etaleCohomology Y R
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)) a)
    (y : etaleCohomology Y R
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)) b) :
    etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) c
        (etaleCohomologyCup Y R
          ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj
            (ModuleCat.of R R)) a b c h x y) =
      etaleCohomologyCup X R
        ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)) a b c h
        (etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) a x)
        (etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) b y) := by
  let CY := (constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj
    (ModuleCat.of R R)
  let e := (etalePullbackConstantIso f R).app (ModuleCat.of R R)
  have hp := etaleCohomologyCup_pullback f R CY a b c h x y
  exact (congrArg (Classical.cohomologyMap e.hom c) hp).trans
    (etaleCohomologyCup_naturality X R e.hom a b c h
      (etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) a x)
      (etaleCohomologyPullbackMap f R CY b y))

end EtaleCohomology
