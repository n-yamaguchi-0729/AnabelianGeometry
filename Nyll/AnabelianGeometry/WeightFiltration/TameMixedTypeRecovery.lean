module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ProCGroups.Abelian.AbelianProPModule
public import Nyll.ProCGroups.Abelian.AbelianProPTransport
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.TameCyclicTypeRecovery
public import Nyll.AnabelianGeometry.WeightFiltration.TameOpenNormalRank
public import Nyll.AnabelianGeometry.WeightFiltration.TameTypeTest
public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetCover
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ZeroBoundaryTypeTest
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma
public import Nyll.ProCGroups.FiniteGroups.SigmaMonotonicity
public import Nyll.ProCGroups.ProC.InverseLimits.ContinuousExtensions
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty

/-! # Type recovery from the corresponding prime-degree geometric covers -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open ProCGroups.Abelian.MixedAbelianProSigma
open scoped IsMulCommutative

namespace AnabelianGeometry.WeightFiltration

universe u

attribute [local instance] CurveModel.isIntegral

local instance tameMixedType_openNormal_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (H : OpenNormalSubgroup G) : CompactSpace H.toSubgroup :=
  isCompact_iff_compactSpace.mp H.toOpenSubgroup.isClosed.isCompact

private theorem sigmaGroup_prime_character_target (p : ℕ) [Fact p.Prime]
    {sigma : Set ℕ} (hp : p ∈ sigma) :
    FiniteGroupClass.sigmaGroup sigma (ULift.{u} (Multiplicative (ZMod p))) :=
  FiniteGroupClass.sigmaGroup_mono (Set.singleton_subset_iff.mpr hp)
    ((FiniteGroupClass.sigmaGroup_singleton_iff_pGroup p _).mpr
      ⟨inferInstance, IsPGroup.of_card (n := 1) (by
        rw [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_multiplicative,
          ZMod.card, pow_one])⟩)

/-- The kernel of a surjective character to the group of order p has index p. -/
theorem index_prime_character_kernel {G : Type u} [Group G] [TopologicalSpace G]
    (p : ℕ) [Fact p.Prime] (f : G →ₜ* ULift.{u} (Multiplicative (ZMod p)))
    (hf : Function.Surjective f) : f.toMonoidHom.ker.index = p := by
  rw [Subgroup.index_ker, f.toMonoidHom.range_eq_top_of_surjective hf, Subgroup.card_top,
    Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_multiplicative, ZMod.card]

private def primeCoverPrimaryEquiv
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    (χ : TwoPrimeSet.Quotient (G := G) sigma sigma' →ₜ* ULift.{u} (Multiplicative (ZMod p)))
    (hχ : Function.Surjective χ) :
    let q : G →ₜ* TwoPrimeSet.Quotient (G := G) sigma sigma' := TwoPrimeSet.mk sigma sigma'
    let H := (χ.comp q).toMonoidHom.ker
    AbelianProPQuotient p H ≃ₜ* AbelianProPQuotient p χ.toMonoidHom.ker := by
  intro q H
  let f := χ.comp q
  have hq : Function.Surjective q := TwoPrimeSet.surjective_mk sigma sigma'
  have hf : Function.Surjective f := hχ.comp hq
  have hclosed : IsClosed (H : Set G) := ContinuousMonoidHom.isClosed_ker f
  let : CompactSpace H := hclosed.isClosedEmbedding_subtypeVal.compactSpace
  let J := ProC.OpenNormalSubgroup.ker f
  let : J.toSubgroup.Normal := J.isNormal'
  let E : (G ⧸ H) ≃* ULift.{u} (Multiplicative (ZMod p)) :=
    QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf
  let : IsMulCommutative (G ⧸ H) := IsMulCommutative.of_comm (fun x y => by
    apply E.injective
    rw [map_mul, map_mul, mul_comm])
  let : DiscreteTopology (G ⧸ H) :=
    QuotientGroup.discreteTopology J.toOpenSubgroup.isOpen
  have hquot : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ H) :=
    HasOpenNormalBasisInClass.of_finite_discrete_mem
      ((FiniteGroupClass.sigmaGroup sigma').mem_of_mulEquiv E.symm
        (sigmaGroup_prime_character_target p (hsub hp)))
  have hretained := TwoPrimeSet.coverKernel_le_ker sigma sigma' hsub hclosed hquot
  have hprimary : AbelianProSigmaQuotient.kernel sigma H ≤ AbelianProPQuotient.kernel p H :=
    AbelianProSigmaQuotient.kernel_le_ker sigma (AbelianProPQuotient.mk p H)
      ((AbelianProPQuotient.hasOpenNormalBasisInClass p H).mono
        (fun {A} _ hA => FiniteGroupClass.sigmaGroup_mono (Set.singleton_subset_iff.mpr hp)
          ((FiniteGroupClass.sigmaGroup_singleton_iff_pGroup p A).mpr hA)))
  have hqmem (x : H) : q x.val ∈ χ.toMonoidHom.ker := x.property
  let Q : H →ₜ* χ.toMonoidHom.ker :=
    { toMonoidHom := (q.toMonoidHom.comp H.subtype).codRestrict _ hqmem
      continuous_toFun := (q.continuous.comp continuous_subtype_val).subtype_mk hqmem }
  have hQ : Function.Surjective Q := by
    intro y
    obtain ⟨x, hx⟩ := hq y.val
    have hxf : x ∈ H := by
      change χ (q x) = 1
      exact (congrArg χ hx).trans y.property
    exact ⟨⟨x, hxf⟩, Subtype.ext hx⟩
  apply AbelianProPQuotient.equivOfSurjectiveKernelLe p Q hQ
  intro x hx
  apply hprimary
  apply hretained
  change x.val ∈ TwoPrimeSet.kernel sigma sigma' G
  change Q x = 1 at hx
  have hx' : q x.val = 1 := congrArg (fun y : χ.toMonoidHom.ker => y.val) hx
  exact (QuotientGroup.eq_one_iff x.val).mp hx'

/-- Continuous isomorphisms of the original primary quotients preserve their adic ranks. -/
theorem primaryEquiv_finrank
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] [TotallyDisconnectedSpace A] [TotallyDisconnectedSpace B]
    (p : ℕ) [Fact p.Prime] (e : AbelianProPQuotient p A ≃ₜ* AbelianProPQuotient p B) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p A)) =
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p B)) := by
  let L := continuousHom_padicLinearMap p
    (AbelianProPQuotient.hasOpenNormalBasisInClass p A)
    (AbelianProPQuotient.hasOpenNormalBasisInClass p B)
    (ContinuousMonoidHom.toContinuousMonoidHom e)
  exact (LinearEquiv.ofBijective L e.bijective).finrank_eq

/-- Corresponding cyclic covers in the two mixed quotients have the same primary rank. -/
theorem primeCover_primary_finrank_eq_of_equiv
    {G₁ G₂ : Type u} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
    [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [CompactSpace G₁] [CompactSpace G₂]
    [T2Space G₁] [T2Space G₂] [TotallyDisconnectedSpace G₁] [TotallyDisconnectedSpace G₂]
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
    (e : TwoPrimeSet.Quotient (G := G₁) sigma sigma' ≃ₜ*
      TwoPrimeSet.Quotient (G := G₂) sigma sigma')
    (χ : TwoPrimeSet.Quotient (G := G₁) sigma sigma' →ₜ* ULift.{u} (Multiplicative (ZMod p)))
    (hχ : Function.Surjective χ) :
    let q₁ : G₁ →ₜ* TwoPrimeSet.Quotient (G := G₁) sigma sigma' := TwoPrimeSet.mk sigma sigma'
    let q₂ : G₂ →ₜ* TwoPrimeSet.Quotient (G := G₂) sigma sigma' := TwoPrimeSet.mk sigma sigma'
    let χ' := χ.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (χ.comp q₁).toMonoidHom.ker)) =
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (χ'.comp q₂).toMonoidHom.ker)) := by
  intro q₁ q₂ χ'
  let : CompactSpace χ.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker χ).isClosedEmbedding_subtypeVal.compactSpace
  let : CompactSpace χ'.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker χ').isClosedEmbedding_subtypeVal.compactSpace
  let E := kernelContinuousMulEquiv e χ.toMonoidHom χ'.toMonoidHom
    (fun x => congrArg χ (e.symm_apply_apply x))
  let : CompactSpace (χ.comp q₁).toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker (χ.comp q₁)).isClosedEmbedding_subtypeVal.compactSpace
  let : CompactSpace (χ'.comp q₂).toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker (χ'.comp q₂)).isClosedEmbedding_subtypeVal.compactSpace
  have h₁ := primaryEquiv_finrank p (primeCoverPrimaryEquiv sigma sigma' hsub p hp χ hχ)
  have h₂ := primaryEquiv_finrank p
    (primeCoverPrimaryEquiv sigma sigma' hsub p hp χ' (hχ.comp e.symm.surjective))
  exact h₁.trans ((AbelianProPQuotient.finrank_eq_of_continuousMulEquiv p E).trans h₂.symm)

private theorem smallBoundary_index_prime_finrank
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (M : CurveModel K F)
    (hg : 1 ≤ genusFF K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hr : Nat.card (M.openBoundaryPlaces j) ≤ 1)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K)) :
    let Ω := SeparableClosure X.functionField
    let x := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
      X.fromSpecStalk (genericPoint X)
    ∀ (H : OpenNormalSubgroup (π₁ᵗ(M.toBase, j, x))), H.toSubgroup.index = p →
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p H.toSubgroup)) =
        if Nat.card (M.openBoundaryPlaces j) = 0 then
          2 + 2 * p * (genusFF K F - 1)
        else 1 + p * (2 * genusFF K F - 1) := by
  intro Ω x H hH
  by_cases hz : Nat.card (M.openBoundaryPlaces j) = 0
  · rw [ite_eq_left hz]
    exact zero_boundary_tame_openNormal_index_prime_finrank M hg j hz p hp H hH
  · rw [ite_eq_right hz]
    have h1 : Nat.card (M.openBoundaryPlaces j) = 1 := by omega
    obtain ⟨ε⟩ := M.nonempty_rationalPoint
    exact one_boundary_tame_openNormal_index_prime_finrank M ε hg j
      j.denseRange_of_isOpenImmersion h1 p hp H hH

section Curves

variable {K F₁ F₂ : Type} [Field K] [IsAlgClosed K] [Field F₁] [Field F₂]
    [Algebra K F₁] [Algebra K F₂] [IsCurveOver K F₁] [IsCurveOver K F₂]
    [Algebra.EssFiniteType K F₁] [Algebra.EssFiniteType K F₂]
    (M₁ : CurveModel K F₁) (M₂ : CurveModel K F₂)
    {X₁ X₂ : Scheme} [IsIntegral X₁] [IsIntegral X₂] [CompactSpace X₁] [CompactSpace X₂]
    (j₁ : X₁ ⟶ M₁.C) (j₂ : X₂ ⟶ M₂.C) [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local notation "x₁" =>
  (Spec.map (CommRingCat.ofHom (algebraMap X₁.functionField (SeparableClosure X₁.functionField))) ≫
    X₁.fromSpecStalk (genericPoint X₁))
local notation "x₂" =>
  (Spec.map (CommRingCat.ofHom (algebraMap X₂.functionField (SeparableClosure X₂.functionField))) ≫
    X₂.fromSpecStalk (genericPoint X₂))
local notation "G₁" => π₁ᵗ(M₁.toBase, j₁, x₁)
local notation "G₂" => π₁ᵗ(M₂.toBase, j₂, x₂)
local notation "r₁" => Nat.card (M₁.openBoundaryPlaces j₁)
local notation "r₂" => Nat.card (M₂.openBoundaryPlaces j₂)
local notation "g₁" => genusFF K F₁
local notation "g₂" => genusFF K F₂

/-- A marked comparison of the actual geometric mixed quotients distinguishes
zero from one puncture in positive genus using one prime in the smaller set. -/
theorem tameMixed_boundaryCard_eq_of_positive_genus
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime]
    (hp : p ∈ sigma) (hpK : IsUnit (p : K))
    (e : TwoPrimeSet.Quotient (G := G₁) sigma sigma' ≃ₜ*
      TwoPrimeSet.Quotient (G := G₂) sigma sigma')
    (hg : g₁ = g₂) (hg₁ : 1 ≤ g₁) (hr : r₁ - 1 = r₂ - 1) : r₁ = r₂ := by
  by_contra hne
  have hr₁ : r₁ ≤ 1 := by omega
  have hr₂ : r₂ ≤ 1 := by omega
  let : IsSepClosed (SeparableClosure X₁.functionField) := inferInstance
  obtain ⟨χ, hχ⟩ := exists_surjective_prime_character_tameAbelianProP_curve M₁ j₁ p hpK hg₁ x₁
  let Z := ULift.{1} (Multiplicative (ZMod p))
  let up : Multiplicative (ZMod p) →ₜ* Z :=
    { toFun := ULift.up
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_uliftUp }
  let f := up.comp (χ.comp (AbelianProPQuotient.mk p G₁))
  have hup : Function.Surjective up := fun t => ⟨t.down, ULift.up_down t⟩
  have hf : Function.Surjective f := hup.comp (hχ.comp (AbelianProPQuotient.surjective_mk p G₁))
  let C : FiniteGroupClass.{1} := FiniteGroupClass.abelianSigmaByAbelianSigma sigma sigma'
  have hfinite : C Z :=
    FiniteGroupClass.abelianSigmaByAbelianSigma_of_commutative sigma sigma'
      (sigmaGroup_prime_character_target p (hsub hp))
  let q₁ : G₁ →ₜ* TwoPrimeSet.Quotient (G := G₁) sigma sigma' := TwoPrimeSet.mk sigma sigma'
  let q₂ : G₂ →ₜ* TwoPrimeSet.Quotient (G := G₂) sigma sigma' := TwoPrimeSet.mk sigma sigma'
  let htarget := HasOpenNormalBasisInClass.of_finite_discrete_mem hfinite
  let hker : TwoPrimeSet.kernel sigma sigma' G₁ ≤ f.toMonoidHom.ker :=
    proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
      (FiniteGroupClass.Hereditary.of_subgroupClosed_isomClosed
        (FiniteGroupClass.abelianSigmaByAbelianSigma_variety sigma sigma').subgroupClosed
        (FiniteGroupClass.isomClosed C)) f htarget
  let φ : TwoPrimeSet.Quotient (G := G₁) sigma sigma' →ₜ* Z :=
    QuotientGroup.liftₜ _ f hker
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨z, hz⟩ := hf y
    exact ⟨q₁ z, hz⟩
  let ψ := φ.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  let H₁ := ProC.OpenNormalSubgroup.ker (φ.comp q₁)
  let H₂ := ProC.OpenNormalSubgroup.ker (ψ.comp q₂)
  have h₁ : H₁.toSubgroup.index = p :=
    index_prime_character_kernel p (φ.comp q₁) (hφ.comp (TwoPrimeSet.surjective_mk sigma sigma'))
  have h₂ : H₂.toSubgroup.index = p :=
    index_prime_character_kernel p (ψ.comp q₂)
      ((hφ.comp e.symm.surjective).comp (TwoPrimeSet.surjective_mk sigma sigma'))
  have hg₂ : 1 ≤ g₂ := hg ▸ hg₁
  have hR := primeCover_primary_finrank_eq_of_equiv sigma sigma' hsub p hp e φ hφ
  change Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p H₁.toSubgroup)) =
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p H₂.toSubgroup)) at hR
  have hrank₁ := smallBoundary_index_prime_finrank M₁ hg₁ j₁ hr₁ p hpK H₁ h₁
  have hrank₂ := smallBoundary_index_prime_finrank M₂ hg₂ j₂ hr₂ p hpK H₂ h₂
  rw [hrank₁, hrank₂, ← hg] at hR
  have hd := cyclic_type_test_ranks_ne p g₁ hg₁
  by_cases hz : r₁ = 0
  · have hz₂ : r₂ ≠ 0 := by omega
    rw [ite_eq_left hz, ite_eq_right hz₂] at hR
    exact hd hR
  · have hz₂ : r₂ = 0 := by omega
    rw [ite_eq_right hz, ite_eq_left hz₂] at hR
    exact hd hR.symm

/-- The genus and the truncated boundary count, once obtained from the first
quotient and its weight filtration, determine the hyperbolicity and hyperbolic
type via the actual corresponding prime-degree geometric covers. -/
theorem tameMixed_hyperbolic_iff_and_type_of_truncated_boundary
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime]
    (hp : p ∈ sigma) (hpK : IsUnit (p : K))
    (e : TwoPrimeSet.Quotient (G := G₁) sigma sigma' ≃ₜ*
      TwoPrimeSet.Quotient (G := G₂) sigma sigma')
    (hg : g₁ = g₂) (hr : r₁ - 1 = r₂ - 1) :
    ((2 < 2 * g₁ + r₁) ↔ (2 < 2 * g₂ + r₂)) ∧
      (2 < 2 * g₁ + r₁ → g₁ = g₂ ∧ r₁ = r₂) := by
  by_cases hg₁ : 1 ≤ g₁
  · have heq := tameMixed_boundaryCard_eq_of_positive_genus M₁ M₂ j₁ j₂
      sigma sigma' hsub p hp hpK e hg hg₁ hr
    exact ⟨by rw [hg, heq], fun _ => ⟨hg, heq⟩⟩
  · have h₁ : g₁ = 0 := by omega
    have h₂ : g₂ = 0 := hg.symm.trans h₁
    constructor
    · rw [h₁, h₂]
      omega
    · intro h
      refine ⟨hg, ?_⟩
      rw [h₁] at h
      omega

end Curves

end AnabelianGeometry.WeightFiltration
