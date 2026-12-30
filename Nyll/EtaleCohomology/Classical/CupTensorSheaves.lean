/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Etale
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Monoidal

/-!
# The tensor unit underlying the original cup coefficients

The actual small étale module sheaves have their symmetric tensor
structure obtained by sheafifying the pointwise module tensor. The
local-equivalence argument passes through the small affine étale site,
so the coefficients stay in their original universe.

The tensor unit is the original regular constant sheaf. Tensoring by
that sheaf is an exact equivalence, and its action on the original Ext
groups becomes the identity under the actual unitors.

The tensor instances are scoped to `EtaleCohomology.ModuleTensor`.
This file does not assert that ordinary tensor preserves arbitrary
quasi-isomorphisms or supplies a derived tensor product.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite Abelian

namespace EtaleCohomology.ModuleTensor

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

private theorem affineModuleLocalEquivalences_monoidal :
    ((Scheme.AffineEtale.topology X).W (A := ModuleCat.{u} R)).IsMonoidal := by
  let e : X.AffineEtale ≌ SmallModel.{u} X.AffineEtale := equivSmallModel.{u} X.AffineEtale
  let J := e.inverse.inducedTopology (Scheme.AffineEtale.topology X)
  have : (e.inverse.sheafPushforwardContinuous (ModuleCat.{u} R)
      J (Scheme.AffineEtale.topology X)).IsEquivalence :=
    (e.sheafCongr (Scheme.AffineEtale.topology X) J (ModuleCat.{u} R)).isEquivalence_functor
  exact GrothendieckTopology.W.transport_isMonoidal
    (Scheme.AffineEtale.topology X) (ModuleCat.{u} R) J e.inverse

/-- Local equivalences of the original module presheaves are stable
under tensoring, proved through the actual dense affine étale subsite. -/
scoped instance localEquivalencesMonoidal :
    (X.smallEtaleTopology.W (A := ModuleCat.{u} R)).IsMonoidal := by
  have : ((Scheme.AffineEtale.topology X).W (A := ModuleCat.{u} R)).IsMonoidal :=
    affineModuleLocalEquivalences_monoidal X R
  exact GrothendieckTopology.W.transport_isMonoidal X.smallEtaleTopology
    (ModuleCat.{u} R) (Scheme.AffineEtale.topology X) (Scheme.AffineEtale.Spec X)

/-- The sheafified module tensor on the original small étale site. -/
scoped instance monoidalCategory :
    MonoidalCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :=
  Sheaf.monoidalCategory X.smallEtaleTopology (ModuleCat.{u} R)

/-- The actual symmetry of the sheafified module tensor. -/
scoped instance symmetricCategory :
    SymmetricCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :=
  Sheaf.symmetricCategory X.smallEtaleTopology (ModuleCat.{u} R)

/-- Left tensoring by the original regular coefficient sheaf is
the identity equivalence under the actual left unitor. -/
scoped instance tensorConstantLeftIsEquivalence :
    (tensorLeft ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (ModuleCat.of R R))).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (leftUnitorNatIso (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))).symm

/-- Right tensoring by the original regular coefficient sheaf is
the identity equivalence under the actual right unitor. -/
scoped instance tensorConstantRightIsEquivalence :
    (tensorRight ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (ModuleCat.of R R))).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (rightUnitorNatIso (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))).symm

scoped instance tensorConstantLeftAdditive :
    (tensorLeft ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (ModuleCat.of R R))).Additive :=
  Functor.additive_of_iso
    (leftUnitorNatIso (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))).symm

scoped instance tensorConstantRightAdditive :
    (tensorRight ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (ModuleCat.of R R))).Additive :=
  Functor.additive_of_iso
    (rightUnitorNatIso (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))).symm

end EtaleCohomology.ModuleTensor
