/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittPrimaryTorsion
public import Nyll.ProCGroups.Abelian.PrimaryTorsion
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-!
# Affine characteristic-primary torsion at an arbitrary geometric point

The actual full topological abelianization has no p-torsion in characteristic p. Primary
detection removes the maximal pro-p quotient, and the existing geometric fiber comparison
removes the generic-basepoint restriction. This concerns the full etale group; no quotient
argument asserts the corresponding tame or proper statement.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace EtaleFundamentalGroups.Cohomology

/-- In characteristic p, the full affine geometric abelianization has no
p-torsion at the geometric generic point. -/
theorem affine_abelianization_eq_one_of_pow_prime_generic
    (X : Scheme) [IsAffine X] [IsIntegral X] [IsNormalIntegral X]
    (Ω : Type) [Field Ω] [Algebra X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω]
    (p : ℕ) [Fact p.Prime] [Nontrivial Γ(X, ⊤)]
    [CharP Γ(X, ⊤) p] [CharP Ω p]
    (a : TopologicalAbelianization (Aut (FiniteEtale.fiber
      (Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
        X.fromSpecStalk (genericPoint X)))))
    (ha : a ^ p = 1) : a = 1 := by
  let xi := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
    X.fromSpecStalk (genericPoint X)
  let G := Aut (FiniteEtale.fiber xi)
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  apply eq_one_of_prime_torsion_of_primaryQuotient_eq_one a ha
  let q := QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
  apply affine_abelianProP_eq_one_of_pow_prime X Ω p (q a)
  change q a ^ p = 1
  rw [← map_pow, ha, map_one]

/-- The full affine geometric abelianization has no p-torsion at any
separably closed geometric point, with all comparisons supplied internally. -/
theorem affine_abelianization_eq_one_of_pow_prime
    (X : Scheme) [IsAffine X] [IsIntegral X] [IsNormalIntegral X]
    (Ω : Type) [Field Ω] [Algebra X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω]
    (p : ℕ) [Fact p.Prime] [Nontrivial Γ(X, ⊤)]
    [CharP Γ(X, ⊤) p] [CharP Ω p]
    {Ω' : Type} [Field Ω'] [IsSepClosed Ω'] (xi : Spec (.of Ω') ⟶ X)
    (a : TopologicalAbelianization (Aut (FiniteEtale.fiber xi)))
    (ha : a ^ p = 1) : a = 1 := by
  let eta := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
    X.fromSpecStalk (genericPoint X)
  let t := Classical.choice (FiniteEtale.nonempty_fiber_iso xi eta)
  let e := TopologicalAbelianization.congr
    (FiniteEtale.fundamentalGroupIsoOfFiberIso xi eta t)
  apply e.injective
  rw [map_one]
  apply affine_abelianization_eq_one_of_pow_prime_generic X Ω p (e a)
  rw [← map_pow, ha, map_one]

end EtaleFundamentalGroups.Cohomology
