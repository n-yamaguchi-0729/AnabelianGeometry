/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCategories.ContinuousHomComparison
public import Nyll.EtaleFundamentalGroups.GaloisCategories.ConnectedActions
public import Nyll.EtaleFundamentalGroups.ContinuousActions.RestrictionFullyFaithful
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.OpenSubgroup
import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorExactness
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FunctorsHomomorphisms.Surjectivity
public import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Surjectivity criteria for functors of Galois categories

The continuous homomorphism on automorphism groups induced by a functor of
Galois categories is surjective exactly when the functor is fully faithful.
Equivalently, it preserves connected objects, lifts points of connected
objects, or induces bijections on points.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂ w

noncomputable section

open CategoryTheory Limits
open scoped FintypeCatDiscrete

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
variable {C' : Type v₁} [Category.{v₂} C'] [GaloisCategory C']
variable (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
variable (F' : C' ⥤ FintypeCat.{w}) [FiberFunctor F']
variable (H : C ⥤ C')

/-- A comparison with the two fibre functors detects exactness of the
underlying functor. No exactness hypothesis on the functor is needed. -/
theorem exactFunctor_of_comp_iso (t : H ⋙ F' ≅ F) : exactFunctor C C' H := by
  have : HasFiniteColimits C' := (FiberFunctor.isGaloisCategory_incl F').hasFiniteColimits
  have : PreservesFiniteLimits (H ⋙ F') := preservesFiniteLimits_of_natIso t.symm
  have : PreservesFiniteColimits (H ⋙ F') := preservesFiniteColimits_of_natIso t.symm
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves H F',
    preservesFiniteColimits_of_reflects_of_preserves H F'⟩

/--
The five equivalent surjectivity criteria for the homomorphism on fundamental
groups induced by a functor of Galois categories.
-/
@[stacks 0BN6]
theorem autHomOfCompIso_surjective_tfae
    [PreservesLimitsOfShape (Discrete PEmpty.{1}) H]
    (t : H ⋙ F' ≅ F) :
    List.TFAE [
      Function.Surjective (autHomOfCompIso H t),
      Nonempty H.FullyFaithful,
      ∀ X : C, IsConnected X → IsConnected (H.obj X),
      ∀ X : C, IsConnected X →
        Nonempty (⊤_ C' ⟶ H.obj X) → Nonempty (⊤_ C ⟶ X),
      ∀ X : C, Function.Bijective
        (fun f : (⊤_ C ⟶ X) ↦
          (PreservesTerminal.iso H).inv ≫ H.map f)] := by
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F) :=
    FiberFunctor.isGaloisCategory_incl F
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F') :=
    FiberFunctor.isGaloisCategory_incl F'
  let d := galoisFunctorDataOfFiberIso F F' H t
  let terminal : IsTerminal (H.obj (⊤_ C)) :=
    terminalIsTerminal.ofIso (PreservesTerminal.iso H).symm
  have compare : (terminalIsTerminal.uniqueUpToIso terminal).hom =
      (PreservesTerminal.iso H).inv := terminal.hom_ext _ _
  have criterion := surjective_inducedHom_tfae F F' H (exactFunctor_of_comp_iso F F' H t)
    t d (⊤_ C) (⊤_ C') terminalIsTerminal terminalIsTerminal terminal
  rw [autHomOfCompIso_eq_data H t d]
  unfold mapFromTerminal at criterion
  rw [compare] at criterion
  exact criterion

end CategoryTheory.PreGaloisCategory
