/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.KummerH1Kernel
public import Nyll.EtaleCohomology.Classical.KummerPullback
public import Nyll.EtaleCohomology.Classical.KummerSequence
public import Nyll.EtaleCohomology.Classical.ProperKummerH1
public import Nyll.EtaleCohomology.Classical.PullbackCohomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Original degree-one Kummer comparison under scheme pullback

Both the original degree-zero Kummer boundary and original degree-one
coefficient inclusion commute with the actual inverse image of sheaves.
The original pullback on H¹(Gm) therefore restricts to its multiplication
kernels. The proved proper-scheme comparison retains these same maps,
including the original finite cyclic coefficient pullback.
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Limits Abelian
open EtaleCohomology.Classical

namespace EtaleCohomology

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The original Kummer inclusion on degree-one cohomology commutes
with actual scheme pullback. -/
theorem etaleRootsOfUnityH1ToMultiplicativeGroup_pullback
    (n : ℕ) (a : Sheaf.H.{u} (etaleRootsOfUnitySheaf Y n) 1) :
    etaleRootsOfUnityH1ToMultiplicativeGroup X n
        (etaleRootsOfUnityCohomologyPullback f n 1 a) =
      etaleMultiplicativeGroupCohomologyPullback f 1
        (etaleRootsOfUnityH1ToMultiplicativeGroup Y n a) := by
  change Sheaf.H.map (kernel.ι (etaleMultiplicativeGroupPower X n)) 1
      (Sheaf.H.map (etaleRootsOfUnityPullback f n) 1
        (etaleAbelianCohomologyPullbackMap f (etaleRootsOfUnitySheaf Y n) 1 a)) =
    Sheaf.H.map (etaleMultiplicativeGroupPullback f) 1
      (etaleAbelianCohomologyPullbackMap f (etaleMultiplicativeGroupSheaf Y) 1
        (Sheaf.H.map (kernel.ι (etaleMultiplicativeGroupPower Y n)) 1 a))
  rw [etaleAbelianCohomologyPullbackMap_naturality,
    ← Sheaf.H.map_comp_apply, etaleRootsOfUnityPullback, kernel.lift_ι,
    Sheaf.H.map_comp_apply]

variable {K : Type u} [Field K] [IsAlgClosed K]
  [IsIntegral X] [IsIntegral Y]

end EtaleCohomology
