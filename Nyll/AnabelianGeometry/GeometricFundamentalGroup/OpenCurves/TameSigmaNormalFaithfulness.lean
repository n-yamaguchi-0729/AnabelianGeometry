/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.TameFixedPrimeFaithfulness
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.TamePreimageCharacters
public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaQuotientH1Faithfulness

/-!
# Full Sigma faithfulness of original tame normal quotients

For every actual open normal subgroup of the original tame group, the quotient action on the
full Sigma residual abelianization is faithful. Original finite-cover geometry and the
actual wild-kernel character comparison supply every hypothesis of the abstract quotient
theorem. This normal-subgroup endpoint is distinct from quantification over all open
subgroups in `IsSigmaAbFaithful`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology ProCGroups ProCGroups.ProC

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

/-- Every actual tame normal quotient of an open hyperbolic curve acts faithfully
on its full Sigma residual abelianization whenever Sigma contains an invertible prime. -/
theorem tame_open_sigmaResidualAction_injective
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hhyperbolic : 0 <
      2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (sigma : Set ℕ) (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K))
    (N : OpenNormalSubgroup (Aut (Tame.tameFiber M.toBase j
      (X.genericExtensionMorphism (SeparableClosure X.functionField))))) :
    Function.Injective (residualAbelianizationQuotientConjugation
      (FiniteGroupClass.sigmaGroup_fullFormation sigma) N.toSubgroup N.isClosed) := by
  obtain ⟨p, hp, hpsigma, hpunit⟩ := hsigma
  let : Fact p.Prime := ⟨hp⟩
  let η := X.genericExtensionMorphism (SeparableClosure X.functionField)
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
  apply sigmaQuotientResidualAction_injective_of_fixedPrime_deckFaithful
    η (Tame.tameProjection M.toBase j η) (Tame.tameProjection_surjective M.toBase j η)
    sigma p hp hpsigma C hpow ?_ ?_ N
  · intro L m t χ
    let : DiscreteTopology (Multiplicative (C m)) := ⟨rfl⟩
    have hP : IsPGroup p (Multiplicative (C m)) :=
      isPGroup_iff_pow_pow_eq_one.mpr fun c => ⟨m, hpow m c⟩
    have hB : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
        (Multiplicative (C m)) := by
      apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
      intro V
      exact ⟨inferInstance, hP.of_surjective (QuotientGroup.mk' V.toSubgroup)
        (QuotientGroup.mk'_surjective _)⟩
    exact Tame.tamePreimage_character_kernel_of_isUnit M.toBase j p hpunit
      L.toSubgroup L.isClosed hB χ
  · intro A hA xi _hxi σ hmono hσ
    have htame : Tame.IsTame M.toBase j A := by
      change trivialMonodromy (FiniteEtale.fiber η)
        (Tame.boundaryWildKernel K X.functionField (SeparableClosure X.functionField)
          M.toBase j (X.fromSpecStalk (genericPoint X))) A
      rw [← Tame.tameProjection_ker M.toBase j]
      exact hmono
    exact tame_open_deck_eq_one_of_fixedPrime_finiteH1_trivial
      M j hboundary hhyperbolic A htame p hp hpunit xi σ hσ

end AnabelianGeometry
