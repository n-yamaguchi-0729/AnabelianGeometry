/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.H1FiniteCover

public import Nyll.EtaleCohomology.Classical.InjectiveResolution
public import Nyll.SchemeTheory.HomologicalAlgebra.InjectiveResolutionMap
public import Nyll.SchemeTheory.HomologicalAlgebra.MapExtendUpNat
public import Nyll.EtaleCohomology.Classical.EtaleRestriction
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Sheaf


/-!
# Classical cohomology and nonnegative injective resolutions

Mapping a zero-extended complex by a zero-preserving functor commutes with
extension: the comparison uses `extendXIso` in nonnegative degrees and
actual zero-object witnesses in negative degrees. This is a constructed
chain isomorphism, not an interchange premise.

The existing extension-homology comparison and exactness of the canonical
abelian-group universe lift then remove the extension and lift from the
classical cohomology calculation. Thus the original small `Sheaf.H` is
computed by actual global sections of the original `ℕ`-indexed resolution.
The existing `InjectiveResolution.isoRightDerivedObj` gives the corresponding
objectwise comparison with `Functor.rightDerived` of actual global sections.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

noncomputable section

universe uC vC uD vD u

open AlgebraicGeometry CategoryTheory Limits Opposite


namespace EtaleCohomology

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

/-- The homology of a zero-extended complex after lifting the coefficient universe
agrees in nonnegative degrees with homology in the original universe. -/
def unliftExtendedHomology {C : Type uC} [Category.{vC} C]
    [HasZeroMorphisms C] [HasZeroObject C] (Γ : C ⥤ AddCommGrpCat.{u})
    [Γ.PreservesZeroMorphisms] (I : CochainComplex C ℕ) (n : ℕ) :
    (((Γ ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (I.extend ComplexShape.embeddingUpNat)).homology (n : ℤ) ≃+
      ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homology n := by
  let U := AddCommGrpCat.uliftFunctor.{u + 1, u}
  let K := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  let B := ((Γ ⋙ U).mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  let e := (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
    (n : ℤ)).mapIso (Functor.mapExtendUpNatIso (Γ ⋙ U) I)
  exact (e ≪≫ B.extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl ≪≫
    (K.sc n).mapHomologyIso U).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift

/-- The original small classical cohomology group is computed by actual global
sections of the original nonnegative injective resolution. Both sides have
carrier universe `u`; extension and universe lift have been explicitly compared
and removed. -/
def etaleAbelianCohomologyNatResolutionEquiv
    (X : Scheme.{u}) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (I : InjectiveResolution F) (n : ℕ) :
    Sheaf.H.{u} F n ≃+
      ((((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (op (⊤_ X.Etale))).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj I.cocomplex).homology n := by
  exact (etaleAbelianCohomologyInjectiveResolutionEquiv X F I n).trans
    (unliftExtendedHomology
      ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op (⊤_ X.Etale)))
      I.cocomplex n)

/-- Étale global sections are additive via the canonical sheaf-evaluation
isomorphism and the existing additive inclusion and evaluation functors. -/
instance etaleAbelianGlobalSections_additive (X : Scheme.{u}) :
    ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (op (⊤_ X.Etale))).Additive :=
  Functor.additive_of_iso
    (sheafSectionsNatIsoEvaluation X.smallEtaleTopology AddCommGrpCat.{u}
      (X := ⊤_ X.Etale)).symm

/-- The actual cohomology presheaf can be computed from the original
injective resolution by restriction and actual global sections. -/
def etaleCohomologyPresheafResolutionEquiv
    (X : Scheme.{u}) (V : X.Etale)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (I : InjectiveResolution F) (n : ℕ) :
    Sheaf.H'.{u} F n V ≃+
      ((((etaleRestriction V.hom AddCommGrpCat.{u}) ⋙
        (sheafSections V.left.smallEtaleTopology AddCommGrpCat.{u}).obj
          (op (⊤_ V.left.Etale))).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I.cocomplex).homology n := by
  let R := etaleRestriction V.hom AddCommGrpCat.{u}
  have : R.Additive :=
    inferInstanceAs (etaleRestriction V.hom AddCommGrpCat.{u}).Additive
  let I' := InjectiveResolution.mapExactPreservingInjectives R I
  exact (etaleCohomologyPresheafRestrictionEquiv V F n).trans
    (etaleAbelianCohomologyNatResolutionEquiv V.left (R.obj F) I' n)

/-- Global sections after actual étale restriction are sections at the
original étale object. -/
def etaleRestrictionSectionsIso {X : Scheme.{u}} (V : X.Etale) :
    etaleRestriction V.hom AddCommGrpCat.{u} ⋙
      (sheafSections V.left.smallEtaleTopology AddCommGrpCat.{u}).obj
        (op (⊤_ V.left.Etale)) ≅
      (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op V) := by
  let eT : (⊤_ V.left.Etale) ≅ Scheme.Etale.mk (𝟙 V.left) :=
    terminalIsTerminal.uniqueUpToIso
      (MorphismProperty.Over.mkIdTerminal
        (P := show MorphismProperty Scheme.{u} from @Etale) V.left)
  let eId : (smallEtaleCompose V.hom).obj (Scheme.Etale.mk (𝟙 V.left)) ≅ V :=
    MorphismProperty.Over.isoMk
      (P := show MorphismProperty Scheme.{u} from @Etale) (Iso.refl _) rfl
  let e := (smallEtaleCompose V.hom).mapIso eT ≪≫ eId
  change (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj
    (op ((smallEtaleCompose V.hom).obj (⊤_ V.left.Etale))) ≅ _
  exact (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).mapIso e.symm.op

/-- Actual cohomology at an étale object is computed by evaluating an
injective resolution of the original sheaf at that object. -/
def etaleCohomologyPresheafEvaluationResolutionEquiv
    (X : Scheme.{u}) (V : X.Etale)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (I : InjectiveResolution F) (n : ℕ) :
    Sheaf.H'.{u} F n V ≃+
      (((((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op V)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex).homology n) := by
  have : ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op V)).Additive :=
    Functor.additive_of_iso
      (sheafSectionsNatIsoEvaluation X.smallEtaleTopology AddCommGrpCat.{u}
        (X := V)).symm
  let e := (NatIso.mapHomologicalComplex (etaleRestrictionSectionsIso V)
    (ComplexShape.up ℕ)).app I.cocomplex
  let eh := (HomologicalComplex.homologyFunctor AddCommGrpCat.{u}
    (ComplexShape.up ℕ) n).mapIso e
  exact (etaleCohomologyPresheafResolutionEquiv X V F I n).trans
    eh.addCommGroupIsoToAddEquiv

end EtaleCohomology
