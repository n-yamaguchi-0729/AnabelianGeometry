/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Etale
public import Nyll.EtaleCohomology.Classical.InjectiveModuleAcyclic
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.MapAlongAcyclic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The additive comparison of module Ext and sheaf cohomology

The left adjoint to forgetting coefficients sends the constant integer sheaf
to a module sheaf corepresenting global sections. The actual adjunction unit
and exact coefficient-forgetting functor give a comparison of Ext groups.
The previously proved acyclicity of underlying native injective module sheaves
makes this comparison bijective in every degree.

Naturality uses the original coefficient morphism and the given adjunction.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian

namespace EtaleCohomology

open Stacks.Cohomology.ExtComparison

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- The coefficient left adjoint on sheaves is obtained by composition and sheafification. -/
def coefficientExtension :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u} R) :=
  Sheaf.composeAndSheafify X.smallEtaleTopology
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).leftAdjoint

/-- The actual coefficient extension is left adjoint to forgetting coefficients. -/
def coefficientExtensionAdjunction :
    coefficientExtension X R ⊣
      Classical.forgetCoefficients.{u + 1, u, u, u}
        (J := X.smallEtaleTopology) (R := R) :=
  Sheaf.adjunction X.smallEtaleTopology
    (Adjunction.ofIsRightAdjoint (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))

/-- The image of the actual constant integer sheaf under the coefficient
left adjoint; its Hom functor is the underlying global-sections functor. -/
def etaleFreeIntegerModuleSheaf : Sheaf X.smallEtaleTopology (ModuleCat.{u} R) :=
  (coefficientExtension X R).obj
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))

/-- The same actual adjunction gives the additive Hom comparison, for use
on the original module injective resolution. -/
def etaleModuleIntegerHomForgetEquiv
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    (etaleFreeIntegerModuleSheaf X R ⟶ F) ≃+
      (((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶
          (Classical.forgetCoefficients.{u + 1, u, u, u}
            (J := X.smallEtaleTopology) (R := R)).obj F) := by
  have : (coefficientExtension X R).Additive :=
    (coefficientExtensionAdjunction X R).left_adjoint_additive
  exact (coefficientExtensionAdjunction X R).homAddEquiv
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) F

/-- The original adjunction unit followed by the exact coefficient-forgetting
Ext map. -/
def etaleModuleExtCohomologyMap
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (n : ℕ) :
    Ext.{u} (etaleFreeIntegerModuleSheaf X R) F n →+
      Sheaf.H.{u} ((Classical.forgetCoefficients.{u + 1, u, u, u}
        (J := X.smallEtaleTopology) (R := R)).obj F) n :=
  extMapAlong.{u, u}
    (Classical.forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology) (R := R))
    ((coefficientExtensionAdjunction X R).unit.app
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)))) F n

/-- The degree-zero comparison is the original coefficient adjunction on morphisms. -/
theorem etaleModuleExtCohomologyMap_mk₀
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    (a : etaleFreeIntegerModuleSheaf X R ⟶ F) :
    etaleModuleExtCohomologyMap X R F 0 (Ext.mk₀ a) =
      Ext.mk₀ (etaleModuleIntegerHomForgetEquiv X R F a) :=
  extMapAlong_mk₀.{u, u}
    (Classical.forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology) (R := R))
    ((coefficientExtensionAdjunction X R).unit.app
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)))) a

theorem etaleModuleExtCohomologyMap_bijective
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (n : ℕ) :
    Function.Bijective (etaleModuleExtCohomologyMap X R F n) := by
  let Z := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let adj := coefficientExtensionAdjunction X R
  exact extMapAlong_bijective_of_subsingleton.{u, u}
    (Classical.forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology) (R := R))
    (adj.unit.app Z) (fun M => (adj.homEquiv Z M).bijective)
    (fun I _ m => etaleInjectiveModule_cohomology_subsingleton X R I m) F n

/-- Naturality for the given coefficient morphism, expressed by ordinary
Yoneda postcomposition in the native module category. -/
theorem etaleModuleExtCohomologyMap_naturality
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} (f : F ⟶ G)
    (n : ℕ) (e : Ext.{u} (etaleFreeIntegerModuleSheaf X R) F n) :
    etaleModuleExtCohomologyMap X R G n (e.comp (Ext.mk₀ f) (add_zero n)) =
      Sheaf.H.map ((Classical.forgetCoefficients.{u + 1, u, u, u}
        (J := X.smallEtaleTopology) (R := R)).map f) n (etaleModuleExtCohomologyMap X R F n e) := by
  unfold etaleModuleExtCohomologyMap
  rw [Sheaf.H.map_apply]
  exact extMapAlong_comp_mk₀
    (Classical.forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology) (R := R))
    ((coefficientExtensionAdjunction X R).unit.app _) f e

end EtaleCohomology
