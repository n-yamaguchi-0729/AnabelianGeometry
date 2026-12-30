/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteGaloisSectionColimitFunctor
public import Nyll.GaloisCohomology.Topology.ContinuousEquivariantTupleLifting
public import Nyll.ValuedFieldTheory.Valuation.Completion.SeparableClosureAutTopology

/-!
# Continuous geometric-section functors

The actual geometric-section coefficient functor takes values in discrete
topological representations. Its homogeneous continuous cochains are functorial
in the actual etale sheaf.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry

namespace EtaleCohomology

variable (K : Type u) [Field K]

/-- Actual coefficient maps as continuous equivariant maps of geometric sections. -/
def finiteGaloisSectionColimitTopRepMap
    {F G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}} (η : F ⟶ G) :
    finiteGaloisSectionColimitTopRep K F ⟶ finiteGaloisSectionColimitTopRep K G := by
  let : TopologicalSpace (finiteGaloisSectionColimit K F) := ⊥
  let : TopologicalSpace (finiteGaloisSectionColimit K G) := ⊥
  have : DiscreteTopology (finiteGaloisSectionColimit K F) := ⟨rfl⟩
  have : DiscreteTopology (finiteGaloisSectionColimit K G) := ⟨rfl⟩
  exact TopRep.ofHom
    ⟨⟨((finiteGaloisSectionColimitFunctor K).map η).hom.toIntLinearMap,
        continuous_of_discreteTopology⟩, fun σ => by
      apply ContinuousLinearMap.ext
      intro x
      exact ConcreteCategory.congr_hom
        (finiteGaloisSectionColimitAction_naturality K η σ) x⟩

/-- The actual geometric-section functor valued in topological representations. -/
def finiteGaloisSectionColimitTopRepFunctor :
    Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} ⥤
      TopRep.{u} ℤ Gal(AlgebraicClosure K/K) where
  obj := finiteGaloisSectionColimitTopRep K
  map := finiteGaloisSectionColimitTopRepMap K
  map_id F := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom ((finiteGaloisSectionColimitFunctor K).map_id F) x
  map_comp η θ := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom ((finiteGaloisSectionColimitFunctor K).map_comp η θ) x

/-- The continuous geometric-section functor is additive. -/
instance finiteGaloisSectionColimitTopRepFunctor_additive :
    (finiteGaloisSectionColimitTopRepFunctor K).Additive where
  map_add := by
    intro F G η θ
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom
      ((finiteGaloisSectionColimitFunctor K).map_add (f := η) (g := θ)) x

/-- Homogeneous continuous cochains of actual geometric sections, as a functor
of the actual etale coefficient sheaf. -/
def finiteGaloisSectionContinuousCochainsFunctor :
    Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} ⥤
      CochainComplex (TopModuleCat.{u} ℤ) ℕ :=
  finiteGaloisSectionColimitTopRepFunctor K ⋙
    TopRep.homogeneousContinuousCochainsFunctor Gal(AlgebraicClosure K/K)

/-- The actual continuous Galois cohomology functor of geometric sections. -/
def finiteGaloisSectionContinuousCohomologyFunctor (n : ℕ) :
    Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} ⥤ TopModuleCat.{u} ℤ :=
  finiteGaloisSectionContinuousCochainsFunctor K ⋙
    HomologicalComplex.homologyFunctor (TopModuleCat.{u} ℤ) (ComplexShape.up ℕ) n

/-- The continuous cochain functor of geometric sections is additive. -/
instance finiteGaloisSectionContinuousCochainsFunctor_additive :
    (finiteGaloisSectionContinuousCochainsFunctor K).Additive := by
  dsimp only [finiteGaloisSectionContinuousCochainsFunctor]
  infer_instance

end EtaleCohomology
