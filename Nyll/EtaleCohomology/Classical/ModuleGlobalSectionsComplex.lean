/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Nyll.EtaleCohomology.Classical.GlobalSectionsComplex
public import Nyll.EtaleCohomology.Classical.ModuleExtCohomology
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Whiskering

/-!
# The module Hom complex and actual global sections

The existing coefficient adjunction and constant-integer sections comparison
identify the Hom functor from the actual free-integer module sheaf with
underlying global sections. The shared from-single comparison then gives a
natural chain isomorphism for the original module complex.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

/-- Module-valued global sections are additive, through the canonical
sheaf evaluation comparison. -/
instance etaleModuleGlobalSections_additive (X : Scheme.{u}) (R : Type u) [CommRing R] :
    ((sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (op (⊤_ X.Etale))).Additive :=
  Functor.additive_of_iso
    (sheafSectionsNatIsoEvaluation X.smallEtaleTopology (ModuleCat.{u} R)
      (X := ⊤_ X.Etale)).symm

/-- A natural additive Hom equivalence identifies the original coyoneda functors. -/
def coyonedaIsoOfNaturalHomEquiv
    {C : Type*} [Category.{v} C] [Preadditive C]
    {D : Type*} [Category.{v} D] [Preadditive D]
    (U : C ⥤ D) (A : C) (B : D)
    (e : ∀ F : C, (A ⟶ F) ≃+ (B ⟶ U.obj F))
    (he : ∀ {F G : C} (a : A ⟶ F) (f : F ⟶ G),
      e G (a ≫ f) = e F a ≫ U.map f) :
    preadditiveCoyoneda.obj (op A) ≅ U ⋙ preadditiveCoyoneda.obj (op B) :=
  NatIso.ofComponents (fun F => (e F).toAddCommGrpIso) (by
    intro F G f
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    change e G (a ≫ f) = e F a ≫ U.map f
    exact he (show A ⟶ F from a) f)

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- Actual module global sections preserve scalar multiples of coefficient
morphisms, by evaluation of the underlying natural transformation. -/
instance etaleModuleGlobalSections_linear :
    Functor.Linear R ((sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (op (⊤_ X.Etale))) where
  map_smul _ _ := rfl

/-- The actual coefficient adjunction identifies the module Hom functor
with underlying global sections, followed by the canonical universe lift. -/
def etaleModuleIntegerHomSectionsIso :
    preadditiveCoyoneda.obj (op (etaleFreeIntegerModuleSheaf X R)) ≅
      (sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op (⊤_ X.Etale)) ⋙
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  let U : Sheaf X.smallEtaleTopology (ModuleCat.{u} R) ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
    Classical.forgetCoefficients.{u + 1, u, u, u}
      (J := X.smallEtaleTopology) (R := R)
  let B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))
  let e : preadditiveCoyoneda.obj (op (etaleFreeIntegerModuleSheaf X R)) ≅
      U ⋙ preadditiveCoyoneda.obj (op B) :=
    coyonedaIsoOfNaturalHomEquiv U (etaleFreeIntegerModuleSheaf X R) B
      (etaleModuleIntegerHomForgetEquiv X R)
      (fun a f => (coefficientExtensionAdjunction X R).homEquiv_naturality_right a f)
  exact e ≪≫ Functor.isoWhiskerLeft U (etaleIntegerHomSectionsIso X)

end EtaleCohomology
