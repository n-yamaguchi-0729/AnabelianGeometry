module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ProCGroups.FiniteGroups.TwoPrimeSetFormation
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.ProSigmaPreimageAbelianization
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameCurveAbTorsionFree
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameHyperbolicSigmaFaithfulness
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualUniversalProperty

/-! # Torsion and center of the geometric mixed quotient for two prime sets -/

@[expose] public section

noncomputable section

open ProCGroups.ProC ProCGroups.FiniteGroupClass
open ProCGroups.FiniteStepSolvableQuotients

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The formation quotient is the mixed Σ quotient of the actual pro-Σ′
quotient, with its original projection. -/
def iteratedEquiv (sigma sigma' : Set ℕ) :
    Quotient (G := G) sigma sigma' ≃ₜ*
      MixedAbelianProSigma.Quotient
        (G := G ⧸ proCResidualCore (sigmaGroup sigma') G) sigma := by
  let R := proCResidualCore (sigmaGroup sigma') G
  let B := G ⧸ R
  let : IsClosed (R : Set G) := proCResidualCore_isClosed _ _
  let : TotallyDisconnectedSpace B :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal R (proCResidualCore_isClosed _ _)
  let p : G →ₜ* B := ⟨QuotientGroup.mk' R, QuotientGroup.continuous_mk⟩
  let M := MixedAbelianProSigma.Quotient (G := B) sigma
  let N := MixedAbelianProSigma.kernel sigma B
  let : IsClosed (N : Set B) := MixedAbelianProSigma.kernel_isClosed sigma
  let : TotallyDisconnectedSpace M :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal N
      (MixedAbelianProSigma.kernel_isClosed sigma)
  let m : B →ₜ* M := MixedAbelianProSigma.mk sigma
  let q : G →ₜ* Quotient (G := G) sigma sigma' := mk sigma sigma'
  have hm : Function.Surjective m := QuotientGroup.mk'_surjective N
  have hp : HasOpenNormalBasisInClass (sigmaGroup sigma') B :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass (sigmaGroup_formation sigma')
  have hM₁ : HasOpenNormalBasisInClass (abelianSigmaByAbelian sigma) M :=
    MixedAbelianProSigma.quotient_hasOpenNormalBasisInClass sigma
  have hM₂ : HasOpenNormalBasisInClass (sigmaGroup sigma') M :=
    hp.of_surjective (sigmaGroup_formation sigma') m hm
  have hM : HasOpenNormalBasisInClass (abelianSigmaByAbelianSigma sigma sigma') M := by
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro U
    exact ⟨hM₁.quotient_mem (abelianSigmaByAbelian_formation sigma) U,
      hM₂.quotient_mem (sigmaGroup_formation sigma') U⟩
  let hHer : Hereditary (abelianSigmaByAbelianSigma sigma sigma') :=
    Hereditary.of_subgroupClosed_isomClosed
      (abelianSigmaByAbelianSigma_variety sigma sigma').subgroupClosed
      (abelianSigmaByAbelianSigma sigma sigma').isomClosed
  let f := lift_proCResidualCoreQuotient hHer (m.comp p) hM
  have hf (x : G) : f (q x) = m (p x) :=
    lift_proCResidualCoreQuotient_mk hHer (m.comp p) hM x
  have hQ := quotient_hasOpenNormalBasisInClass (G := G) sigma sigma'
  have hQ₂ : HasOpenNormalBasisInClass (sigmaGroup sigma') (Quotient (G := G) sigma sigma') :=
    hQ.mono (fun {_} _ h => h.2)
  let l : B →ₜ* Quotient (G := G) sigma sigma' :=
    lift_proCResidualCoreQuotient (sigmaGroup_fullFormation sigma').hereditary q hQ₂
  have hl : N ≤ l.toMonoidHom.ker := by
    change MixedAbelianProSigma.kernel sigma B ≤ l.toMonoidHom.ker
    rw [← MixedAbelianProSigma.residualCore_eq_kernel]
    exact proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
      (Hereditary.of_subgroupClosed_isomClosed (abelianSigmaByAbelian_subgroupClosed sigma)
        (abelianSigmaByAbelian sigma).isomClosed) l (hQ.mono (fun {_} _ h => h.1))
  let b : M →ₜ* Quotient (G := G) sigma sigma' := ProCGroups.QuotientGroup.liftₜ N l hl
  have hb (x : G) : b (m (p x)) = q x :=
    lift_proCResidualCoreQuotient_mk (sigmaGroup_fullFormation sigma').hereditary q hQ₂ x
  have hbf : Function.LeftInverse b f := by
    intro x
    obtain ⟨a, rfl⟩ := surjective_mk (G := G) sigma sigma' x
    rw [hf a, hb a]
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨s, rfl⟩ := hm y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R s
    exact ⟨q x, hf x⟩
  exact ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous
    ⟨hbf.injective, hfs⟩

/-- The iterated comparison retains the original group representatives. -/
theorem iteratedEquiv_apply_mk (sigma sigma' : Set ℕ) (x : G) :
    iteratedEquiv sigma sigma' (mk sigma sigma' x) =
      MixedAbelianProSigma.mk sigma
        (QuotientGroup.mk' (proCResidualCore (sigmaGroup sigma') G) x) := rfl

/-- The geometric hypotheses imply torsion-freeness and center-freeness for the two-prime-set
formation quotient. -/
theorem torsionFree_centerFree
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma')
    (hG : IsAbTorsionFree G) (hfaith : IsSigmaAbFaithful sigma G) :
    IsTorsionFreeGroup (Quotient (G := G) sigma sigma') ∧
      Subgroup.center (Quotient (G := G) sigma sigma') = ⊥ := by
  let R := proCResidualCore (sigmaGroup sigma') G
  let B := G ⧸ R
  let : IsClosed (R : Set G) := proCResidualCore_isClosed _ _
  let : TotallyDisconnectedSpace B :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal R (proCResidualCore_isClosed _ _)
  let p : G →ₜ* B := ⟨QuotientGroup.mk' R, QuotientGroup.continuous_mk⟩
  have hp : IsMaximalProCQuotient (sigmaGroup sigma') p.toMonoidHom :=
    isMaximalProCQuotient_residualCore (sigmaGroup_formation sigma')
      (sigmaGroup_fullFormation sigma').hereditary
  have hB := hG.of_maximalProSigmaQuotient sigma' p hp
  have hfaithB := hfaith.of_maximalProSigmaQuotient sigma sigma' hsub p hp
  let P := ProfiniteGrp.of B
  let e := iteratedEquiv (G := G) sigma sigma'
  have hT := MixedAbelianProSigma.isTorsionFreeGroup_quotient_of_isAbTorsionFree sigma P hB
  have hC :=
    MixedAbelianProSigma.center_eq_bot_quotient_of_isAbTorsionFree_of_isSigmaAbFaithful
      sigma P hB hfaithB
  refine ⟨?_, ?_⟩
  · intro x hx
    apply e.injective
    rw [map_one]
    obtain ⟨n, hn, hpow⟩ := hx.exists_pow_eq_one
    apply hT (e x)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩
  · apply le_antisymm ?_ bot_le
    intro x hx
    have hm : e x ∈ Subgroup.center (MixedAbelianProSigma.Quotient (G := B) sigma) := by
      rw [← Subgroup.map_center_eq e]
      exact ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp (hC ▸ hm)).trans
      (map_one e).symm))

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The two-prime-set quotient of the geometric tame group of a hyperbolic curve over an
algebraically closed field is torsion-free and center-free. -/
theorem tame_curve_twoPrimeSet_torsionFree_centerFree
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hh : 0 < 2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma')
    (hell : ∃ ell : ℕ, ell.Prime ∧ ell ∈ sigma ∧ ell ≠ ringChar K)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    IsTorsionFreeGroup (TwoPrimeSet.Quotient (G := π₁ᵗ(M.toBase, j, x)) sigma sigma') ∧
      Subgroup.center (TwoPrimeSet.Quotient (G := π₁ᵗ(M.toBase, j, x)) sigma sigma') = ⊥ := by
  have hunit : ∃ ell : ℕ, ell.Prime ∧ ell ∈ sigma ∧ IsUnit (ell : K) := by
    obtain ⟨ell, hp, hs, hc⟩ := hell
    refine ⟨ell, hp, hs, isUnit_iff_ne_zero.mpr ?_⟩
    intro hz
    exact hc (CharP.ringChar_of_prime_eq_zero hp hz).symm
  exact TwoPrimeSet.torsionFree_centerFree sigma sigma' hsub
    (isAbTorsionFree_tame_fundamentalGroup_any_point M j x)
    (isSigmaAbFaithful_tame_fundamentalGroup_hyperbolic M j hh sigma hunit x)

end AnabelianGeometry
