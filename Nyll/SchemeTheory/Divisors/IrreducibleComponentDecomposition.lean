/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.EtaleIrreducibleComponents
public import Nyll.SchemeTheory.Divisors.ReducedIrreducibleComponentGeometry
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.NoetherianSpace

/-!
# Actual decomposition into reduced irreducible components

For a locally Noetherian scheme with domain stalks, the original
reduced irreducible components are disjoint open and closed subschemes.
Their original inclusions induce an actual coproduct isomorphism onto
the original scheme. If the scheme is Noetherian, the same actual
component index is finite. The construction also covers the empty scheme.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The actual coproduct of the original reduced components maps to
the original scheme through their original closed immersions. -/
def reducedIrreducibleComponentsToScheme :
    (∐ fun Z : irreducibleComponents X => X.reducedIrreducibleComponent Z.val Z.property) ⟶ X :=
  Sigma.desc fun Z => X.reducedIrreducibleComponentι Z.val Z.property

/-- Each actual coproduct coordinate retains its original component immersion. -/
theorem ι_reducedIrreducibleComponentsToScheme (Z : irreducibleComponents X) :
    Sigma.ι (fun W : irreducibleComponents X =>
        X.reducedIrreducibleComponent W.val W.property) Z ≫
      X.reducedIrreducibleComponentsToScheme =
        X.reducedIrreducibleComponentι Z.val Z.property :=
  Sigma.ι_comp_desc _ _

section DomainStalks

variable [IsLocallyNoetherian X]
  (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x))

include hdom

/-- Domain stalks make each actual reduced component immersion open. -/
theorem reducedIrreducibleComponentι_isOpenImmersion
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    IsOpenImmersion (X.reducedIrreducibleComponentι Z hZ) := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    have : IsDomain (X.presheaf.stalk x) := hdom x
    infer_instance
  have : IsReduced X := isReduced_of_isReduced_stalk X
  apply isOpenImmersion_of_isClosedImmersion_of_isOpen_range
  rw [range_reducedIrreducibleComponentι]
  exact isOpen_irreducibleComponent_of_isDomain_stalk X hdom Z hZ

/-- The ranges of distinct original component immersions are disjoint. -/
theorem pairwise_disjoint_reducedIrreducibleComponent_ranges :
    Pairwise (fun Z W : irreducibleComponents X =>
      Disjoint (Set.range (X.reducedIrreducibleComponentι Z.val Z.property))
        (Set.range (X.reducedIrreducibleComponentι W.val W.property))) := by
  intro Z W hZW
  rw [range_reducedIrreducibleComponentι, range_reducedIrreducibleComponentι]
  apply Set.disjoint_left.mpr
  intro x hxZ hxW
  exact hZW (irreducibleComponents_eq_of_mem X hdom Z W x hxZ hxW)

/-- The original component inclusions give an actual isomorphism
from their coproduct onto the original scheme. -/
theorem reducedIrreducibleComponentsToScheme_isIso :
    IsIso X.reducedIrreducibleComponentsToScheme := by
  have (Z : irreducibleComponents X) :
      IsOpenImmersion (X.reducedIrreducibleComponentι Z.val Z.property) :=
    reducedIrreducibleComponentι_isOpenImmersion X hdom Z.val Z.property
  have : IsOpenImmersion X.reducedIrreducibleComponentsToScheme :=
    isOpenImmersion_sigmaDesc _ _
      (pairwise_disjoint_reducedIrreducibleComponent_ranges X hdom)
  have : Epi X.reducedIrreducibleComponentsToScheme.base := by
    rw [TopCat.epi_iff_surjective]
    intro x
    let Z : irreducibleComponents X :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    have hx : x ∈ Set.range (X.reducedIrreducibleComponentι Z.val Z.property) := by
      rw [range_reducedIrreducibleComponentι]
      exact mem_irreducibleComponent
    obtain ⟨z, hz⟩ := hx
    refine ⟨Sigma.ι (fun W : irreducibleComponents X =>
      X.reducedIrreducibleComponent W.val W.property) Z z, ?_⟩
    change (Sigma.ι _ Z ≫ X.reducedIrreducibleComponentsToScheme) z = x
    rw [ι_reducedIrreducibleComponentsToScheme]
    exact hz
  exact IsOpenImmersion.isIso X.reducedIrreducibleComponentsToScheme

/-- The original scheme is the actual disjoint union of its original
reduced integral components, without supplied decomposition data. -/
def reducedIrreducibleComponentsIso :
    (∐ fun Z : irreducibleComponents X => X.reducedIrreducibleComponent Z.val Z.property) ≅ X := by
  have : IsIso X.reducedIrreducibleComponentsToScheme :=
    reducedIrreducibleComponentsToScheme_isIso X hdom
  exact asIso X.reducedIrreducibleComponentsToScheme

end DomainStalks

/-- On a Noetherian scheme the actual component index used by the
same coproduct decomposition is finite. -/
@[instance_reducible]
def irreducibleComponentsFintype [IsNoetherian X] : Fintype (irreducibleComponents X) :=
  (NoetherianSpace.finite_irreducibleComponents (α := X)).fintype

end AlgebraicGeometry.Scheme
