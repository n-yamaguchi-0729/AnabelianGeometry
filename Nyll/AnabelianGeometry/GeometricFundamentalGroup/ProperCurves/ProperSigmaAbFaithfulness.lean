/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperFixedPrimeFaithfulness
public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaH1Faithfulness
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConnectedCurveModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbFaithfulness
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotientTransport
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-!
# Full Sigma ab-faithfulness of actual proper hyperbolic curve groups

Every open subgroup is realized by its actual connected finite etale cover, whose smooth
proper model remains hyperbolic. Fixed-prime geometric deck faithfulness then detects every
open normal quotient on its full Sigma residual abelianization. The original Sigma and
arbitrary base characteristic are retained.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology
open ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

/-- The actual fundamental group of a proper hyperbolic curve is Sigma-ab-faithful
whenever Sigma contains an invertible prime. All open subgroups and open normal
subgroups in the definition are actual geometric covers; no faithfulness is assumed. -/
theorem isSigmaAbFaithful_fundamentalGroup_proper_hyperbolic
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 2 ≤ genusFF K F)
    (sigma : Set ℕ)
    (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ M.C) :
    IsSigmaAbFaithful sigma (Aut (FiniteEtale.fiber geom)) := by
  obtain ⟨p, hp, hpsigma, hpunit⟩ := hsigma
  let C (m : ℕ) := AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))
  have : ∀ m : ℕ, Finite (C m) := fun m => by
    let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact inferInstanceAs (Finite (Additive (rootsOfUnity (p ^ m) K)))
  have hpow : ∀ (m : ℕ) (c : Multiplicative (C m)), c ^ (p ^ m) = 1 := by
    intro m
    change ∀ c : rootsOfUnity (p ^ m) K, c ^ (p ^ m) = 1
    intro c
    apply Subtype.ext
    exact c.property
  intro H
  have : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  have : CompactSpace H :=
    H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  intro N
  obtain ⟨A, hA, geomA, _, eA, _⟩ :=
    FiniteEtale.exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup geom H
  have : IsConnected A := FiniteEtale.isConnected_of_connectedSpace_left A
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  have : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  let : Algebra K A.left.functionField :=
    (baseToFunctionField (show A.left ⟶ Spec (.of K) from A.hom ≫ M.toBase)).toAlgebra
  obtain ⟨hC, hFT, P, i, _, hgenus⟩ :=
    exists_curveModel_of_connected_finiteEtale M A
  let E : FiniteEtale P.C ≌ FiniteEtale A.left :=
    MorphismProperty.Over.pullbackIso (@IsFiniteEtale : MorphismProperty Scheme) ⊤ i
  have : (FiniteEtale.pullback i.inv).IsEquivalence := E.isEquivalence_functor
  let e : H ≃ₜ* Aut (FiniteEtale.fiber (geomA ≫ i.inv)) :=
    eA.symm.trans (FiniteEtale.fundamentalGroupEquivOfPullbackEquivalence i.inv geomA)
  let N' : OpenNormalSubgroup (Aut (FiniteEtale.fiber (geomA ≫ i.inv))) :=
    ProCGroups.ProC.OpenNormalSubgroup.map
      (e : H →ₜ* Aut (FiniteEtale.fiber (geomA ≫ i.inv)))
      e.toHomeomorph.isOpenMap e.surjective N
  have hfaith := sigmaResidualAction_injective_of_fixedPrime_deckFaithful
    (geomA ≫ i.inv) sigma p hp hpsigma C hpow
    (fun B _ xi σ hσ =>
      deck_eq_one_of_fixedPrime_finiteH1_trivial P (hgenus hg) B p hp hpunit xi σ hσ) N'
  exact (residualAbelianizationQuotientConjugation_injective_map_iff
    (ProCGroups.FiniteGroupClass.sigmaGroup_fullFormation sigma) e
    (N : Subgroup H) N.isClosed).mp hfaith

end AnabelianGeometry
