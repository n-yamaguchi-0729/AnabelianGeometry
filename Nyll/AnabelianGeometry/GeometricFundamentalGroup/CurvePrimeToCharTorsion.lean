/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPCharacters
public import Nyll.ProCGroups.Abelian.PrimaryTorsion

/-!
# Prime-to-characteristic torsion in the original curve abelianization

The already constructed actual p-adic product proves torsion-freeness of the primary
quotient. Prime torsion injects into that quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

/-- The actual invertible-primary abelian curve group has no torsion. -/
theorem isMulTorsionFree_abelianProP_curve_of_isUnit
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    IsMulTorsionFree (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi))) := by
  obtain ⟨s, _, ⟨e⟩⟩ := exists_padicProductEquiv_abelianProP_curve M j p hp xi
  refine ⟨?_⟩
  intro n hn a b _ hab
  apply e.injective
  funext i
  apply ULift.ext
  apply Multiplicative.toAdd.injective
  apply nsmul_right_injective hn
  have he : e a ^ n = e b ^ n := by
    rw [← map_pow, ← map_pow, hab]
  exact congrArg (fun z => (z i).down.toAdd) he

/-- Every prime-to-characteristic torsion element of the actual full
topological abelianization is trivial. -/
theorem curve_abelianization_eq_one_of_pow_prime_of_isUnit
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (a : TopologicalAbelianization (Aut (FiniteEtale.fiber xi))) (ha : a ^ p = 1) :
    a = 1 := by
  let G := Aut (FiniteEtale.fiber xi)
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  have : IsMulTorsionFree (AbelianProPQuotient p G) :=
    isMulTorsionFree_abelianProP_curve_of_isUnit M j p hp xi
  apply eq_one_of_prime_torsion_of_primaryQuotient_eq_one a ha
  let q := QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
  apply (pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero).mp
  change q a ^ p = 1
  rw [← map_pow, ha, map_one]

end AnabelianGeometry.GeometricFundamentalGroup
