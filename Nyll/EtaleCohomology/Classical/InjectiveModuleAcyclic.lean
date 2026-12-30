/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.CoefficientSheaves
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Module.ULift
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModuleSheafAcyclicity

/-!
# Classical acyclicity of native injective module sheaves

The constant integer sheaf is sectionwise torsion-free. Stacks 03FD
therefore gives vanishing of its higher Ext groups into the abelian
sheaf underlying any injective module sheaf.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace EtaleCohomology

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- A native injective module sheaf is acyclic for classical global
sections after forgetting coefficients, over an arbitrary scheme. -/
theorem etaleInjectiveModule_cohomology_subsingleton
    (I : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) [Injective I] (n : ℕ) :
    Subsingleton (Sheaf.H.{u}
      ((Classical.forgetCoefficients.{u + 1, u, u, u}
        (J := X.smallEtaleTopology) (R := R)).obj I)
      (n + 1)) := by
  let Z := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  have hZ : ∀ V, Module.IsTorsionFree ℤ (Z.obj.obj V) :=
    ModuleSheafCohomology.isTorsionFree_sheafify X.smallEtaleTopology
      ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
      (fun _ => (Module.Flat.isTorsionFree : Module.IsTorsionFree ℤ (ULift.{u} ℤ)))
  have hz := Stacks.Cohomology.ModuleSheaf.ext_eq_zero_of_isTorsionFree.{u, u, u, u, u + 1}
    X.smallEtaleTopology R I Z hZ n
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end EtaleCohomology
