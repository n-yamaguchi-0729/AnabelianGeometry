/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module


public import Nyll.SchemeTheory.Modules.Sections.SectionsGluing
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import StacksFrontier.CategoryTheory.Localization.Monoidal

/-! # Tensor structure by localization

Use the identity change of scalars in the general module sheafification
adjunction. Its class of local equivalences is tensor stable by Stacks,
so the Stacks monoidal localization supplies the symmetric tensor and
the comparison for the reflector.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace SheafOfModules

open AlgebraicCurves.Foundations.Algebra.Proofs
open PresheafOfModules_isMonoidal_inverseImage_W_toPresheaf.PresheafOfModules

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}) (h𝒪 : Presheaf.IsSheaf J (𝒪 ⋙ forget₂ CommRingCat RingCat))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

/-- The sheaf of rings obtained by forgetting commutativity. -/
abbrev ringSheaf : Sheaf J RingCat.{u} := ⟨𝒪 ⋙ forget₂ CommRingCat RingCat, h𝒪⟩

/-- Presheaves of modules over the underlying ring presheaf. -/
abbrev PMod := IsMonoidalW.PMod 𝒪

/-- The class of morphisms inverted by sheafification. -/
abbrev presheafW (J : GrothendieckTopology C) (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}) :
    MorphismProperty (PMod 𝒪) :=
  IsMonoidalW.W (J := J) 𝒪

/-- The functor sending a module presheaf to its associated sheaf. -/
abbrev sheafifyFunctor : PMod 𝒪 ⥤ SheafOfModules.{u} (ringSheaf 𝒪 h𝒪) :=
  IsMonoidalW.shf 𝒪 (ringSheaf 𝒪 h𝒪) (𝟙 _)

/-- Forget the sheaf condition on a sheaf of modules. -/
abbrev toPMod : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪) ⥤ PMod 𝒪 :=
  IsMonoidalW.inc 𝒪 (ringSheaf 𝒪 h𝒪) (𝟙 _)

/-- The adjunction between sheafification and inclusion. -/
abbrev sheafifyAdj : sheafifyFunctor 𝒪 h𝒪 ⊣ toPMod 𝒪 h𝒪 :=
  IsMonoidalW.adj 𝒪 (ringSheaf 𝒪 h𝒪) (𝟙 _)

instance : (toPMod 𝒪 h𝒪).Faithful := (sheafifyAdj 𝒪 h𝒪).fullyFaithfulROfIsIsoCounit.faithful
instance : (toPMod 𝒪 h𝒪).Full := (sheafifyAdj 𝒪 h𝒪).fullyFaithfulROfIsIsoCounit.full

instance : (sheafifyFunctor 𝒪 h𝒪).IsLocalization (presheafW J 𝒪) := inferInstance

include h𝒪 in
theorem presheafW_isMonoidal : (presheafW J 𝒪).IsMonoidal :=
  PresheafOfModules.isMonoidal_inverseImage_W_toPresheaf 𝒪 (ringSheaf 𝒪 h𝒪) (𝟙 _)

variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

/-- The comparison between the sheafified tensor unit and the sheaf unit. -/
def sheafifyUnitIso : (sheafifyFunctor 𝒪 h𝒪).obj (𝟙_ (PMod 𝒪)) ≅
    (unit (ringSheaf 𝒪 h𝒪) : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) :=
  (asIso (sheafifyAdj 𝒪 h𝒪).counit).app (unit (ringSheaf 𝒪 h𝒪))

instance monoidalCategoryOfPresheaf : MonoidalCategory (SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) := by
  have stable := presheafW_isMonoidal 𝒪 h𝒪
  exact CategoryTheory.Localization.monoidalCategory (sheafifyFunctor 𝒪 h𝒪) (presheafW J 𝒪)
    (sheafifyUnitIso 𝒪 h𝒪)

instance symmetricCategoryOfPresheaf : SymmetricCategory (SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) := by
  have stable := presheafW_isMonoidal 𝒪 h𝒪
  exact CategoryTheory.Localization.symmetricCategory (sheafifyFunctor 𝒪 h𝒪) (presheafW J 𝒪)
    (sheafifyUnitIso 𝒪 h𝒪)

instance sheafifyFunctor_monoidal : (sheafifyFunctor 𝒪 h𝒪).Monoidal := by
  have stable := presheafW_isMonoidal 𝒪 h𝒪
  exact (CategoryTheory.Localization.coreMonoidal (sheafifyFunctor 𝒪 h𝒪) (presheafW J 𝒪)
    (sheafifyUnitIso 𝒪 h𝒪)).toMonoidal

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
@[simp] theorem tensorUnit_eq : 𝟙_ (SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) = unit _ := rfl

instance monoidalClosedOfPresheaf : MonoidalClosed (SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) :=
  Monoidal.Reflective.monoidalClosed (sheafifyAdj 𝒪 h𝒪)

/-- Compare a tensor of sheaves with the reflector applied to the presheaf tensor. -/
def tensorIsoSheafify (L M : SheafOfModules.{u} (ringSheaf 𝒪 h𝒪)) :
    (sheafifyFunctor 𝒪 h𝒪).obj (L.val ⊗ M.val) ≅ L ⊗ M :=
  (Functor.Monoidal.μIso (sheafifyFunctor 𝒪 h𝒪) L.val M.val).symm.trans
    ((asIso (sheafifyAdj 𝒪 h𝒪).counit).app L ⊗ᵢ
      (asIso (sheafifyAdj 𝒪 h𝒪).counit).app M)

end SheafOfModules

namespace AlgebraicGeometry

variable (X : Scheme.{u})

instance Scheme.PresheafOfModules.monoidalCategory : MonoidalCategory X.PresheafOfModules :=
  inferInstanceAs (MonoidalCategory (SheafOfModules.PMod X.sheaf.obj))

instance Scheme.PresheafOfModules.symmetricCategory : SymmetricCategory X.PresheafOfModules :=
  inferInstanceAs (SymmetricCategory (SheafOfModules.PMod X.sheaf.obj))

instance Scheme.PresheafOfModules.monoidalClosed : MonoidalClosed X.PresheafOfModules :=
  inferInstanceAs (MonoidalClosed (SheafOfModules.PMod X.sheaf.obj))

instance Scheme.Modules.monoidalCategory : MonoidalCategory X.Modules :=
  SheafOfModules.monoidalCategoryOfPresheaf (J := Opens.grothendieckTopology X)
    X.sheaf.obj X.ringCatSheaf.property

instance Scheme.Modules.symmetricCategory : SymmetricCategory X.Modules :=
  SheafOfModules.symmetricCategoryOfPresheaf (J := Opens.grothendieckTopology X)
    X.sheaf.obj X.ringCatSheaf.property

instance Scheme.Modules.monoidalClosed : MonoidalClosed X.Modules :=
  SheafOfModules.monoidalClosedOfPresheaf (J := Opens.grothendieckTopology X)
    X.sheaf.obj X.ringCatSheaf.property

variable {X}

/-- The tensor product of two modules on a scheme. -/
abbrev Scheme.Modules.tensor (L M : X.Modules) : X.Modules := L ⊗ M

/-- The internal Hom from a module to the tensor unit on the scheme. -/
abbrev Scheme.Modules.tensorDual (L : X.Modules) : X.Modules := (ihom L).obj (𝟙_ X.Modules)

@[simp] theorem Scheme.Modules.tensorUnit_eq :
    𝟙_ X.Modules = SheafOfModules.unit X.ringCatSheaf := rfl

namespace Scheme.Modules

theorem exists_hom_ne_zero (M : X.Modules) (σ : Γ(M, ⊤)) (hσ : σ ≠ 0) :
    ∃ s : 𝟙_ X.Modules ⟶ M, s ≠ 0 := by
  let E := unitHomEquivTop M
  refine ⟨E σ, fun h => hσ ?_⟩
  have zero : E.symm 0 = 0 := by
    change (Hom.app (0 : 𝟙_ X.Modules ⟶ M) ⊤) (1 : Γ(X, ⊤)) = 0
    rw [Hom.zero_app]; rfl
  exact (E.symm_apply_apply σ).symm.trans ((congrArg E.symm h).trans zero)

end Scheme.Modules

variable (X) in
/-- The sheafification functor from module presheaves to sheaves of modules on a scheme. -/
abbrev Scheme.Modules.sheafify : X.PresheafOfModules ⥤ X.Modules :=
  SheafOfModules.sheafifyFunctor X.sheaf.obj X.ringCatSheaf.property

instance : (Scheme.Modules.sheafify X).Monoidal :=
  SheafOfModules.sheafifyFunctor_monoidal (J := Opens.grothendieckTopology X)
    X.sheaf.obj X.ringCatSheaf.property

/-- The scheme-module comparison between the sheafified presheaf tensor product and the sheaf tensor
  product. -/
def Scheme.Modules.tensorIsoSheafify (L M : X.Modules) :
    (Scheme.Modules.sheafify X).obj (L.val ⊗ M.val) ≅ L ⊗ M :=
  SheafOfModules.tensorIsoSheafify X.sheaf.obj X.ringCatSheaf.property L M

end AlgebraicGeometry

end
