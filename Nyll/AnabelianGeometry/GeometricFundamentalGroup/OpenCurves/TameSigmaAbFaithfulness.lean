/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.TameRelativeFixedPrimeFaithfulness
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.TamePreimageCharacters
public import Nyll.EtaleFundamentalGroups.Cohomology.SigmaRelativeQuotientFaithfulness
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeMonodromyComposition
public import Nyll.ProCGroups.Topologies.RestrictedPreimageCharacters
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbFaithfulness

/-!
# Full Sigma ab-faithfulness of the original tame hyperbolic curve group

Every open subgroup is realized by its original connected etale cover. Relative quotient
kernels retain actual tame monodromy on the composed cover. Original tame Euler growth and
finite-character transfer detect the relative deck action. The conclusion quantifies over
every open subgroup and retains the full original set Sigma in every characteristic.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology ProCGroups ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

/-- Actual relative monodromy converts the original tame Euler argument into
faithfulness for a relative quotient kernel. -/
private theorem tame_relative_kernel_deckFaithful
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hhyperbolic : 0 <
      2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (B : FiniteEtale X) [IsConnected B] [ConnectedSpace B.left]
    (y : Spec (.of (SeparableClosure X.functionField)) ⟶ B.left)
    (hy : y ≫ B.hom = X.genericExtensionMorphism (SeparableClosure X.functionField))
    (R : Subgroup (Aut (FiniteEtale.fiber y)))
    (hR : (Tame.tameProjection M.toBase j
      (X.genericExtensionMorphism (SeparableClosure X.functionField))).toMonoidHom.ker.comap
      (FiniteEtale.pointedFundamentalGroupHom B.hom y _ hy).toMonoidHom ≤ R)
    (hBmono : trivialMonodromy
      (FiniteEtale.fiber (X.genericExtensionMorphism (SeparableClosure X.functionField)))
      (Tame.tameProjection M.toBase j
        (X.genericExtensionMorphism (SeparableClosure X.functionField))).toMonoidHom.ker B)
    (p : ℕ) (hp : p.Prime) (hpunit : IsUnit (p : K))
    (A : FiniteEtale B.left) [hA : IsGalois A]
    (x : Spec (.of (SeparableClosure X.functionField)) ⟶ A.left)
    (hx : x ≫ A.hom = y) (σ : Aut A)
    (hmono : trivialMonodromy (FiniteEtale.fiber y) R A)
    (hσ : ∀ m c, constantCohomologyPullback σ.asIso.hom.left
      (AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))) 1 c = c) : σ = 1 := by
  let Ω := SeparableClosure X.functionField
  let η := X.genericExtensionMorphism Ω
  let f := Tame.tameProjection M.toBase j η
  let i := FiniteEtale.pointedFundamentalGroupHom B.hom y η hy
  rcases A with ⟨⟨Y, ⟨⟨⟩⟩, a⟩, ha⟩
  let : IsFiniteEtale a := ha
  let A : FiniteEtale B.left := FiniteEtale.mk a
  have : IsGalois A := hA
  have : ConnectedSpace A.left := FiniteEtale.connectedSpace_left_of_isConnected A
  have : IsFiniteEtale B.hom := B.prop
  let T : FiniteEtale X := FiniteEtale.mk (a ≫ B.hom)
  have : ConnectedSpace T.left := inferInstanceAs (ConnectedSpace A.left)
  have : IsConnected T := FiniteEtale.isConnected_of_connectedSpace_left T
  let r : T ⟶ B := MorphismProperty.Over.homMk a rfl
  have : IsGalois (FiniteEtale.mk r.left) := hA
  have hrel : trivialMonodromy (FiniteEtale.fiber y)
      (f.toMonoidHom.ker.comap i.toMonoidHom) A := by
    apply (trivialMonodromy_iff (FiniteEtale.fiber y)
      (f.toMonoidHom.ker.comap i.toMonoidHom) A).mpr
    intro b hb z
    exact (trivialMonodromy_iff (FiniteEtale.fiber y) R A).mp hmono b (hR hb) z
  have htotal : trivialMonodromy (FiniteEtale.fiber η) f.toMonoidHom.ker T :=
    FiniteEtale.trivialMonodromy_total_of_relative B A x y η hx hy
      f.toMonoidHom.ker hBmono hrel
  have htame : Tame.IsTame M.toBase j T := by
    change trivialMonodromy (FiniteEtale.fiber η)
      (Tame.boundaryWildKernel K X.functionField Ω M.toBase j
        (X.fromSpecStalk (genericPoint X))) T
    rw [← Tame.tameProjection_ker M.toBase j]
    exact htotal
  exact tame_relative_deck_eq_one_of_fixedPrime_finiteH1_trivial
    M j hboundary hhyperbolic T B htame r p hp hpunit x σ hσ

/-- The actual tame group of an open hyperbolic curve is Sigma-ab-faithful, with all original
open subgroups and no hidden group hypotheses. -/
theorem isSigmaAbFaithful_tame_fundamentalGroup_open_hyperbolic
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hhyperbolic : 0 <
      2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (sigma : Set ℕ) (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K)) :
    IsSigmaAbFaithful sigma (Aut (Tame.tameFiber M.toBase j
      (X.genericExtensionMorphism (SeparableClosure X.functionField)))) := by
  obtain ⟨p, hp, hpsigma, hpunit⟩ := hsigma
  let : Fact p.Prime := ⟨hp⟩
  let Ω := SeparableClosure X.functionField
  let η := X.genericExtensionMorphism Ω
  let f := Tame.tameProjection M.toBase j η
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
  apply isSigmaAbFaithful_quotient_of_relative_deckFaithful η f
    (Tame.tameProjection_surjective M.toBase j η) sigma p hp hpsigma C hpow
  · intro L hL m t χ
    let : DiscreteTopology (Multiplicative (C m)) := ⟨rfl⟩
    have hP : IsPGroup p (Multiplicative (C m)) :=
      isPGroup_iff_pow_pow_eq_one.mpr fun a => ⟨m, hpow m a⟩
    have hBasis : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
        (Multiplicative (C m)) := by
      apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
      intro V
      exact ⟨inferInstance, hP.of_surjective (QuotientGroup.mk' V.toSubgroup)
        (QuotientGroup.mk'_surjective _)⟩
    exact Tame.tamePreimage_character_kernel_of_isUnit
      M.toBase j p hpunit L hL hBasis χ
  · intro B hB hBconn y hy R hR hBmono A hA x hx σ hmono hσ
    exact tame_relative_kernel_deckFaithful M j hboundary hhyperbolic B y hy R hR
      hBmono p hp hpunit A x hx σ hmono hσ

end AnabelianGeometry
