/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.KummerH1AdditiveStructures
public import Nyll.EtaleCohomology.Classical.KummerH2KernelPowerTransition
public import Nyll.EtaleCohomology.Classical.FieldKummer
public import Nyll.EtaleCohomology.Classical.KummerH2Kernel
public import Nyll.EtaleCohomology.Classical.KummerPullback
public import Nyll.EtaleCohomology.Classical.KummerSequence
public import Nyll.EtaleCohomology.Classical.MultiplicativeGroup
public import Nyll.EtaleCohomology.Classical.PullbackCohomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.Small
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Functoriality of the original degree-two Kummer kernel

The power transition on the original roots-of-unity sheaves restricts to
the original H² kernels. Under the Kummer boundary equivalence, it is the
quotient reduction H¹(Gm)/(n*m) → H¹(Gm)/n. In particular these kernel
transitions are surjective for invertible exponents. Scheme pullback also
restricts to the kernels and corresponds to the actual pullback on H¹(Gm)
modulo n. The comparison retains both original cohomology maps.
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Limits

namespace EtaleCohomology

attribute [local instance] kummerFunctorialityH1AddZero
  kummerFunctorialityH1IsAddCommutative kummerFunctorialityH1QuotientAddZero

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private theorem cohomology_pullback_square
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {P Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (i : F ⟶ G) (j : P ⟶ Q)
    (r : (etaleAbelianPullback f).obj F ⟶ P) (s : (etaleAbelianPullback f).obj G ⟶ Q)
    (h : r ≫ j = (etaleAbelianPullback f).map i ≫ s) {m : ℕ} (x : Sheaf.H.{u} F m) :
    Sheaf.H.map j m (Sheaf.H.map r m (etaleAbelianCohomologyPullbackMap f F m x)) =
      Sheaf.H.map s m (etaleAbelianCohomologyPullbackMap f G m (Sheaf.H.map i m x)) := by
  rw [etaleAbelianCohomologyPullbackMap_naturality,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, h]

/-- The actual H² coefficient map commutes with the original pullback of
units and roots of unity. -/
theorem etaleRootsOfUnityH2ToMultiplicativeGroup_pullback
    (n : ℕ) (a : Sheaf.H.{u} (etaleRootsOfUnitySheaf Y n) 2) :
    etaleRootsOfUnityH2ToMultiplicativeGroup X n
        (etaleRootsOfUnityCohomologyPullback f n 2 a) =
      etaleMultiplicativeGroupCohomologyPullback f 2
        (etaleRootsOfUnityH2ToMultiplicativeGroup Y n a) :=
  cohomology_pullback_square f (kernel.ι (etaleMultiplicativeGroupPower Y n))
    (kernel.ι (etaleMultiplicativeGroupPower X n)) (etaleRootsOfUnityPullback f n)
    (etaleMultiplicativeGroupPullback f) (by rw [etaleRootsOfUnityPullback, kernel.lift_ι]) a

/-- The original pullback on H¹(Gm) descends to its quotient by n. -/
def etaleKummerH1QuotientPullback (n : ℕ) :
    (Sheaf.H.{u} (etaleMultiplicativeGroupSheaf Y) 1 ⧸
      (nsmulAddMonoidHom
        (α := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf Y) 1) n).range) →+
    (Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 ⧸
      (nsmulAddMonoidHom
        (α := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) n).range) := by
  let A := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf Y) 1
  let B := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1
  let p : A →+ B := etaleMultiplicativeGroupCohomologyPullback f 1
  refine QuotientAddGroup.map (nsmulAddMonoidHom (α := A) n).range
    (nsmulAddMonoidHom (α := B) n).range p ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨p b, (map_nsmul p n b).symm⟩

/-- The induced quotient pullback uses the original H¹(Gm) pullback on
representatives. -/
theorem etaleKummerH1QuotientPullback_mk
    (n : ℕ) (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf Y) 1) :
    etaleKummerH1QuotientPullback f n
        (QuotientAddGroup.mk
          (s := (nsmulAddMonoidHom
            (α := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf Y) 1) n).range) a) =
      QuotientAddGroup.mk
        (s := (nsmulAddMonoidHom
          (α := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) n).range)
        (etaleMultiplicativeGroupCohomologyPullback f 1 a) := rfl

end EtaleCohomology
