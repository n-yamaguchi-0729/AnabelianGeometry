/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import Nyll.EtaleCohomology.Sites.SheafFunctors
public import Nyll.EtaleCohomology.Sites.SetSheafFunctors
public import Nyll.EtaleCohomology.Sites.PullbackStalks
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Functor.TwoSquare
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Underlying set sheaves of étale module sheaves

The underlying set of a constant étale module sheaf is constant.
-/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
namespace EtaleCohomology
variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- Forget the module structure of an étale sheaf. -/
def etaleModuleUnderlying :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} R) ⥤ Sheaf X.smallEtaleTopology (Type u) :=
  sheafCompose X.smallEtaleTopology (forget (ModuleCat.{u} R))

/-- The underlying set sheaf of a constant module sheaf is the constant set sheaf. -/
def etaleConstantModuleUnderlyingIso :
    constantSheaf X.smallEtaleTopology (ModuleCat.{u} R) ⋙ etaleModuleUnderlying X R ≅
      forget (ModuleCat.{u} R) ⋙ constantSheaf X.smallEtaleTopology (Type u) := by
  let : X.smallEtaleTopology.PreservesSheafification (forget (ModuleCat.{u} R)) :=
    GrothendieckTopology.PreservesSheafification.transport
      X.smallEtaleTopology (Scheme.AffineEtale.topology X) (Scheme.AffineEtale.Spec X)
      (Type u) (forget (ModuleCat.{u} R))
  exact constantCommuteCompose X.smallEtaleTopology (forget (ModuleCat.{u} R))

end EtaleCohomology
