/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkHenselianMap
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNormalDomain
public import Mathlib.RingTheory.Algebraic.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalLocalExactSequence

/-!
# Injectivity of the actual stalk map into a Henselian target

Stacks gives algebraicity over a domain directly from ind-étaleness.
For a normal local domain the stalk is a domain, so the base square lifts
injectivity from the original map to the induced map from the stalk.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- Every geometric stalk over a domain is algebraic over the base ring. -/
theorem geometricStalk_isAlgebraic
    {R Ω : Type u} [CommRing R] [IsDomain R] [Field Ω] (φ : R →+* Ω) :
    let : Algebra R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
      (geometricStalkStructureMap φ).toAlgebra
    Algebra.IsAlgebraic R (geometricStalk (Spec.map (CommRingCat.ofHom φ))) := by
  intro actualStructureAlgebra
  exact isAlgebraic_of_indEtale R (FractionRing R) _ (geometricStalk_ind_etale φ)

/-- An injective local map from a normal local domain to a
Henselian target induces an injective map from its actual geometric stalk.
Injectivity is deduced from algebraicity and the literal base square. -/
theorem geometricStalkToHenselian_injective
    {R S : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
    [CommRing S] [HenselianLocalRing S]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Injective f) :
    Function.Injective (geometricStalkToHenselian f) := by
  let φ : R →+* IsLocalRing.ResidueField S := (IsLocalRing.residue S).comp f
  let G := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R G := (geometricStalkStructureMap φ).toAlgebra
  let : Algebra R S := f.toAlgebra
  let : Algebra G S := (geometricStalkToHenselian f).toAlgebra
  have : IsScalarTower R G S :=
    IsScalarTower.of_algebraMap_eq' (geometricStalkToHenselian_comp_structure f).symm
  have : Algebra.IsAlgebraic R G := geometricStalk_isAlgebraic φ
  exact Algebra.IsAlgebraic.injective_tower_top G hf

end EtaleFundamentalGroups.StrictHenselian
