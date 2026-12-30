/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.OpenClosedSequence
public import Nyll.EtaleCohomology.Sites.SheafFunctors
public import Nyll.EtaleCohomology.Sites.Stalks
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.FinallySmall
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Geometric stalks of inverse image

The pullback adjunction for over categories identifies geometric lifts through
base change. This identifies the corresponding points of the small étale site
and supplies the smallness needed for their stalks.

Taking mates under the constructed inverse-image/direct-image adjunction and
the stalk/skyscraper adjunction gives the stalk formula for inverse image.
Geometric stalks then detect preservation of short exact sequences.
-/


@[expose] public section

open Stacks.EtaleCohomology (smallEtaleBaseChange)

noncomputable section

universe u

open Stacks.EtaleCohomology (coverPreserving_smallEtaleBaseChange pointSmallEtaleComapFiberIso)
open CategoryTheory.GrothendieckTopology.Point (isoOfFiberIso sheafFiberIso)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace EtaleCohomology

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

variable (R : Type u) [CommRing R]

/-- The geometric stalk of inverse image is the stalk at the composite geometric point. -/
def etalePullbackStalkIso :
    etalePullback f R ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      (Scheme.pointSmallEtale (s ≫ f)).sheafFiber :=
  ((conjugateIsoEquiv
    ((etalePullbackPushforwardAdjunction f R).comp
      (Scheme.pointSmallEtale s).skyscraperSheafAdjunction)
    ((Scheme.pointSmallEtale s).comap (smallEtaleBaseChange f)
      (coverPreserving_smallEtaleBaseChange f)).skyscraperSheafAdjunction).symm
    ((Scheme.pointSmallEtale s).skyscraperSheafFunctorCompSheafPushforwardContinuous
      (smallEtaleBaseChange f) (coverPreserving_smallEtaleBaseChange f) (ModuleCat.{u} R))).symm ≪≫
    (sheafFiberIso (isoOfFiberIso (pointSmallEtaleComapFiberIso f s)) (ModuleCat.{u} R)).symm

/-- Inverse image on the small étale sites preserves short exact sequences. -/
lemma etalePullback_shortExact
    (S : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} R)))
    (hS : S.ShortExact) : (S.map (etalePullback f R)).ShortExact := by
  apply (shortExact_iff_residueStalk X R _).mpr
  intro x
  let sx := Stacks.EtaleCohomology.residueGeometricPoint X x
  exact ShortComplex.shortExact_of_iso
    (S.mapNatIso (etalePullbackStalkIso f sx R).symm)
    (hS.map_of_exact (Scheme.pointSmallEtale (sx ≫ f)).sheafFiber)

instance etalePullback_additive : (etalePullback f R).Additive := by
  let : PreservesBinaryBiproducts (etalePullback f R) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (etalePullback f R)
  exact CategoryTheory.Functor.additive_of_preservesBinaryBiproducts (etalePullback f R)

instance etalePullback_preservesFiniteLimits : PreservesFiniteLimits (etalePullback f R) := by
  apply (CategoryTheory.Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (etalePullback f R)).mpr
  intro S hS
  have h := etalePullback_shortExact f R S hS
  exact ⟨h.exact, h.mono_f⟩

end EtaleCohomology
