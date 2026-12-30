/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AbelianRestrictionPullback
public import Nyll.EtaleCohomology.Classical.Adic
public import Nyll.EtaleCohomology.Classical.FiniteLevelScalarApproximation
public import Nyll.EtaleCohomology.Classical.IrreducibleComponentCohomology
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# The original finite coefficient groups on the actual components

The proved component decomposition, with the original inverse-image
constant-sheaf comparison, gives an equivalence between the original
finite-level cohomology group and the original groups on the actual
component schemes. It preserves the original reduction maps.

Naturality for the scalar endomorphism of each finite coefficient group
also proves linearity for the adic action.
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open EtaleCohomology.Classical

namespace EtaleCohomology

/-- Actual etale restriction preserves the original constant
abelian sheaves through the same original inverse-image adjunction. -/
def etaleAbelianRestrictionConstantIso {U X : Scheme.{u}} (f : U ⟶ X) [Etale f] :
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
        etaleRestriction f AddCommGrpCat.{u} ≅
      constantSheaf U.smallEtaleTopology AddCommGrpCat.{u} :=
  Functor.isoWhiskerLeft (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u})
      (etaleAbelianPullbackRestrictionIso f).symm ≪≫
    etaleAbelianPullbackConstantIso f

/-- Étale cohomology as an additive group varying with the constant coefficients. -/
def constantEtaleCohomologyFunctor (Y : Scheme.{u}) (i : ℕ) :
    AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙ Sheaf.functorH Y.smallEtaleTopology i

/-- Cohomology of the restriction of a constant sheaf to an étale object. -/
def restrictedConstantCohomologyFunctor {X : Scheme.{u}} (V : X.Etale) (i : ℕ) :
    AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    etaleRestriction V.hom AddCommGrpCat.{u}) ⋙ Sheaf.functorH V.left.smallEtaleTopology i

/-- The canonical identification is natural in the constant abelian group. -/
def etaleRestrictionConstantCohomologyIso {X : Scheme.{u}} (V : X.Etale) (i : ℕ) :
    restrictedConstantCohomologyFunctor V i ≅ constantEtaleCohomologyFunctor V.left i :=
  Functor.isoWhiskerRight (etaleAbelianRestrictionConstantIso V.hom)
    (Sheaf.functorH V.left.smallEtaleTopology i)

/-- Restricting a constant sheaf induces the usual cohomology equivalence. -/
def etaleRestrictionConstantCohomologyEquiv
    {X : Scheme.{u}} (V : X.Etale) (A : AddCommGrpCat.{u}) (i : ℕ) :
    (restrictedConstantCohomologyFunctor V i).obj A ≃+
      (constantEtaleCohomologyFunctor V.left i).obj A :=
  ((etaleRestrictionConstantCohomologyIso V i).app A).addCommGroupIsoToAddEquiv

variable (X : Scheme.{u}) [IsNoetherian X]
  (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x))

local notation "U" => reducedIrreducibleComponentEtale X hdom

-- Bundle the groups before forming the dependent product. This keeps the
-- site comparison independent of the chosen model of the components.
local notation "C" => constantEtaleCohomologyFunctor
local notation "D" => restrictedConstantCohomologyFunctor

/-- The component comparison before replacing restricted sheaves by constants. -/
def restrictedComponentsCohomologyEquiv (A : AddCommGrpCat.{u}) (i : ℕ) :
    (C X i).obj A ≃+ ∀ Z : irreducibleComponents X, (D (U Z) i).obj A :=
  reducedIrreducibleComponentsCohomologyEquiv X hdom
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) i

/-- Constant-coefficient cohomology is the product of the component groups. -/
def reducedComponentsConstantCohomologyEquiv (A : AddCommGrpCat.{u}) (i : ℕ) :
    (C X i).obj A ≃+ ∀ Z : irreducibleComponents X, (C (U Z).left i).obj A :=
  (restrictedComponentsCohomologyEquiv X hdom A i).trans
    (AddEquiv.piCongrRight fun Z => etaleRestrictionConstantCohomologyEquiv (U Z) A i)

/-- The component decomposition commutes with every homomorphism of coefficients. -/
theorem reducedComponentsConstantCohomologyEquiv_naturality
    {A B : AddCommGrpCat.{u}} (φ : A ⟶ B) (i : ℕ) (a : (C X i).obj A)
    (Z : irreducibleComponents X) :
    reducedComponentsConstantCohomologyEquiv X hdom B i ((C X i).map φ a) Z =
      (C (U Z).left i).map φ (reducedComponentsConstantCohomologyEquiv X hdom A i a Z) := by
  let aZ := restrictedComponentsCohomologyEquiv X hdom A i a Z
  have h : restrictedComponentsCohomologyEquiv X hdom B i ((C X i).map φ a) Z =
      (D (U Z) i).map φ aZ :=
    reducedIrreducibleComponentsCohomologyEquiv_naturality X hdom
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map φ) i a Z
  have hn := (etaleRestrictionConstantCohomologyIso (U Z) i).hom.naturality φ
  exact (congrArg (etaleRestrictionConstantCohomologyEquiv (U Z) B i) h).trans
    (ConcreteCategory.congr_hom hn aZ)

/-- The original finite coefficient cohomology is the actual finite
family of the same original groups on the component schemes. -/
def finiteLevelComponentCohomologyEquiv (ℓ n i : ℕ) :
    finiteLevelCohomology X ℓ n i ≃+
      ∀ Z : irreducibleComponents X, finiteLevelCohomology (U Z).left ℓ n i :=
  reducedComponentsConstantCohomologyEquiv X hdom (ellPowerCoefficients ℓ n) i

/-- Each original finite reduction becomes the original reduction
on the same actual component. -/
theorem finiteLevelComponentCohomologyEquiv_reduction (ℓ n i : ℕ)
    (a : finiteLevelCohomology X ℓ (n + 1) i) (Z : irreducibleComponents X) :
    finiteLevelComponentCohomologyEquiv X hdom ℓ n i (finiteLevelReduction X ℓ n i a) Z =
      finiteLevelReduction (U Z).left ℓ n i
        (finiteLevelComponentCohomologyEquiv X hdom ℓ (n + 1) i a Z) :=
  reducedComponentsConstantCohomologyEquiv_naturality X hdom
    (AddCommGrpCat.ofHom (ellPowerReduction ℓ n)) i a Z

/-- The actual finite component comparison respects the original
adic scalar action by naturality in the coefficient group. -/
theorem finiteLevelComponentCohomologyEquiv_smul
    (ℓ : ℕ) [Fact ℓ.Prime] (n i : ℕ) (r : ℤ_[ℓ])
    (a : finiteLevelCohomology X ℓ n i) (Z : irreducibleComponents X) :
    finiteLevelComponentCohomologyEquiv X hdom ℓ n i (r • a) Z =
      r • finiteLevelComponentCohomologyEquiv X hdom ℓ n i a Z := by
  let : Module ℤ_[ℓ] (ellPowerCoefficients.{u} ℓ n) := ellPowerPadicModule ℓ n
  exact reducedComponentsConstantCohomologyEquiv_naturality X hdom
    (AddCommGrpCat.ofHom (smulAddHom ℤ_[ℓ] (ellPowerCoefficients.{u} ℓ n) r)) i a Z

end EtaleCohomology
