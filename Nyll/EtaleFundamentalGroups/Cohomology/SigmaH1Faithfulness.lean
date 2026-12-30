/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaDeckComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Mathlib.CategoryTheory.Galois.GaloisObjects

/-!
# Geometric deck faithfulness supplies actual Sigma quotient faithfulness

Every open normal subgroup is realized by its actual pointed Galois cover. The original
subgroup inclusion identifies conjugation with deck pullback. Detection by an allowed
prime-power coefficient family therefore proves faithfulness on the full Sigma residual
abelianization.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC

namespace EtaleFundamentalGroups.Cohomology

universe u

/-- Actual geometric faithfulness on an allowed prime-power coefficient family proves
faithfulness of every open normal quotient on its full Sigma residual abelianization. -/
theorem sigmaResidualAction_injective_of_fixedPrime_deckFaithful
    {S : Scheme.{u}} [ConnectedSpace S]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ S)
    (sigma : Set ℕ) (p : ℕ) (hp : p.Prime) (hpsigma : p ∈ sigma)
    (C : ℕ → AddCommGrpCat.{u}) [∀ m, Finite (C m)]
    (hpow : ∀ (m : ℕ) (c : Multiplicative (C m)), c ^ (p ^ m) = 1)
    (hfaithful : ∀ (A : FiniteEtale S) [IsGalois A]
      (_xi : Spec (.of Ω) ⟶ A.left) (σ : Aut A),
      (∀ (m : ℕ) c, constantCohomologyPullback σ.asIso.hom.left (C m) 1 c = c) → σ = 1)
    (N : OpenNormalSubgroup (Aut (FiniteEtale.fiber geom))) :
    Function.Injective (residualAbelianizationQuotientConjugation
      (ProCGroups.FiniteGroupClass.sigmaGroup_fullFormation sigma)
      N.toSubgroup N.isClosed) := by
  obtain ⟨A, hA, xi, hxi, e, _, he⟩ :=
    FiniteEtale.exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible geom N
  have : IsGalois A := hA
  have : ConnectedSpace A.left := FiniteEtale.connectedSpace_left_of_isConnected A
  subst geom
  apply (injective_iff_map_eq_one _).mpr
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
  apply (QuotientGroup.eq_one_iff (N := N.toSubgroup) g).mpr
  let x := FiniteEtale.liftedFiberPoint A xi
  let σ : Aut A :=
    (evaluationEquivOfIsGalois (C := FiniteEtale S)
      (FiniteEtale.fiber (X := S) (xi ≫ A.hom)) A x).symm (g • x)
  have hs : (FiniteEtale.fiber (X := S) (xi ≫ A.hom)).map σ.asIso.hom x = g • x :=
    evaluationEquivOfIsGalois_symm_fiber (C := FiniteEtale S)
      (FiniteEtale.fiber (X := S) (xi ≫ A.hom)) A x (g • x)
  have hσ : σ = 1 := hfaithful A xi σ (fun m c =>
    constantH1Pullback_deck_eq_self_of_sigmaResidualAction_eq_one
      A xi sigma N.toSubgroup N.isClosed e he σ g hs hq
      p hp hpsigma m (C m) (hpow m) c)
  rw [hσ] at hs
  change (FiniteEtale.fiber (X := S) (xi ≫ A.hom)).map (𝟙 A) x = g • x at hs
  rw [CategoryTheory.Functor.map_id] at hs
  have hstab : MulAction.stabilizer (Aut (FiniteEtale.fiber (X := S) (xi ≫ A.hom))) x =
      N.toSubgroup :=
    FiniteEtale.liftedFiberPoint_stabilizer_eq_of_groupEquiv (S := S)
      (xi ≫ A.hom) A xi rfl N.toSubgroup e he
  rw [← hstab]
  exact MulAction.mem_stabilizer_iff.mpr hs.symm

end EtaleFundamentalGroups.Cohomology
