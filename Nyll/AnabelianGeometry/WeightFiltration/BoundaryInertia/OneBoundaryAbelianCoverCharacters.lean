/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SmallBoundaryAbelianCovers
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.CyclicCoverRank
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFundamentalGroup
public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent
public import Nyll.ProCGroups.Abelian.SigmaExactSequence
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Commutators.Basic
public import Nyll.ProCGroups.Profinite.OpenSubgroups

/-!
# Cyclic character counts for abelian covers of a one-point complement

The proper extension gives the Euler characteristic of the original open
cover. The full characteristic-zero character counts then use that exponent
at every power of the coefficient prime.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients
open scoped commutatorElement

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

private theorem natCard_primePowerCharacters_eq
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (n : ℕ) :
    Nat.card (G →ₜ* Multiplicative (ZMod (p ^ n))) =
      Nat.card (AbelianProPQuotient p G →ₜ* Multiplicative (ZMod (p ^ n))) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  apply Nat.card_congr
  exact
    { toFun χ := AbelianProPQuotient.liftPrimePowerCharacter p n χ
      invFun χ := χ.comp (AbelianProPQuotient.mk p G)
      left_inv χ := by
        ext a
        rfl
      right_inv χ := by
        ext a
        obtain ⟨g, rfl⟩ := AbelianProPQuotient.surjective_mk p G a
        rfl }

/-- The exact prime-power character counts of an actual abelian cover of a
one-point complement have the Euler characteristic exponent of its degree. -/
theorem natCard_primePowerCharacters_oneBoundary_abelianCover
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale X) [IsGalois W] (w : (FiniteEtale.fiber xi).obj W)
    (xiW : Spec (.of Ω) ⟶ W.left)
    (D : Type) [CommGroup D] [Finite D] (eW : (Aut W)ᵐᵒᵖ ≃* D)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (π₁ᵉᵗ(xiW) →ₜ* Multiplicative (ZMod (p ^ n))) =
      (p ^ n) ^ (1 + Nat.card ((FiniteEtale.fiber xi).obj W) * (2 * genusFF K F - 1)) := by
  have hp : IsUnit (p : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨V, hV, _, _, _, i, _⟩ :=
    exists_compactification_abelianCover_of_boundaryCard_le_one
      M ε j hj hr.le xi W inferInstance w D eW
  let : IsGalois V := hV
  have htest := one_boundary_pullback_cover_type_test_of_isUnit
    M hg j hr W V i xi xiW ⟨p, (Fact.out : p.Prime).pos⟩ hp (Fact.out : p.Prime).one_lt
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  have : IsNormalIntegral X := IsNormalIntegral.of_isOpenImmersion j
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace
    (show W.left ⟶ X from W.hom)
  have : SmoothOfRelativeDimension 1 (j ≫ M.toBase) :=
    smoothOfRelativeDimension_comp 0 1 j M.toBase
  let f : W.left ⟶ Spec (.of K) := W.hom ≫ j ≫ M.toBase
  have : SmoothOfRelativeDimension 1 f :=
    smoothOfRelativeDimension_comp 0 1 W.hom (j ≫ M.toBase)
  have : IsSeparated f := by dsimp only [f]; infer_instance
  have : QuasiCompact f := by dsimp only [f]; infer_instance
  let : Algebra K W.left.functionField := (baseToFunctionField f).toAlgebra
  obtain ⟨N, k, hk, _, _⟩ := exists_curveModel_openImmersion_of_smooth_curve K f
  let : IsOpenImmersion k := hk
  have hcoh := GeometricFundamentalGroup.natCard_finiteH1_eq_pow_genus_boundary_of_isUnit
    N k ⟨p, (Fact.out : p.Prime).pos⟩ hp xiW
  rw [hcoh] at htest
  change Nat.log p (p ^ (2 * genusFF K W.left.functionField +
    (Nat.card (N.openBoundaryPlaces k) - 1))) = _ at htest
  rw [Nat.log_pow (Fact.out : p.Prime).one_lt] at htest
  rw [natCard_primePowerCharacters_eq n,
    GeometricFundamentalGroup.natCard_abelianProP_curve_characters N k p hp xiW n, htest]

/-- An actual open normal subgroup with abelian quotient has its exact
prime-power character counts given by the geometric covering degree. -/
theorem natCard_primePowerCharacters_oneBoundary_openNormal
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (U : OpenNormalSubgroup (π₁ᵉᵗ(xi)))
    (hU : Subgroup.closedCommutator (π₁ᵉᵗ(xi)) ≤ U.toSubgroup)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (U.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n))) =
      (p ^ n) ^ (1 + U.toSubgroup.index * (2 * genusFF K F - 1)) := by
  obtain ⟨W, hW, xiW, hxiW, e, hdegree, he⟩ :=
    FiniteEtale.exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible xi U
  let : IsGalois W := hW
  let w := (FiniteEtale.fiberObjEquivHom xi W).symm (Over.homMk xiW hxiW)
  let q := finiteEtaleGaloisCoverQuotientMonoidHom xi W hW w
  let a := FiniteEtale.pointedFundamentalGroupHom W.hom xiW xi hxiW
  have hea (g : π₁ᵉᵗ(xiW)) : (e g).val = a g :=
    (he g).trans (FiniteEtale.pointedFundamentalGroupHom_apply W.hom xiW xi hxiW g).symm
  have hrange : a.toMonoidHom.range = U.toSubgroup := by
    ext g
    constructor
    · rintro ⟨t, rfl⟩
      exact hea t ▸ (e t).property
    · intro hg
      obtain ⟨t, ht⟩ := e.surjective (⟨g, hg⟩ : U)
      exact ⟨t, (hea t).symm.trans (congrArg Subtype.val ht)⟩
  have hker : q.ker = U.toSubgroup := by
    dsimp only [q]
    rw [finiteEtaleGaloisCoverQuotientMonoidHom_ker]
    exact (FiniteEtale.pointedFundamentalGroupHom_range_eq_stabilizer W xiW xi hxiW).symm.trans
      hrange
  let D := (Aut W)ᵐᵒᵖ
  let : Finite D := Finite.of_equiv ((FiniteEtale.fiber xi).obj W)
    ((evaluationEquivOfIsGalois (FiniteEtale.fiber xi) W w).symm.trans MulOpposite.opEquiv)
  have hq : Function.Surjective q :=
    finiteEtaleGaloisCoverQuotientMonoidHom_surjective xi W hW w
  let : CommGroup D :=
    { (inferInstance : Group D) with
      mul_comm := by
        intro x y
        obtain ⟨g, rfl⟩ := hq x
        obtain ⟨h, rfl⟩ := hq y
        apply commutatorElement_eq_one_iff_mul_comm.mp
        rw [← map_commutatorElement]
        change ⁅g, h⁆ ∈ q.ker
        rw [hker]
        exact hU (Subgroup.commutator_le_closedCommutator _ (Subgroup.commutator_mem_commutator
          (Subgroup.mem_top g) (Subgroup.mem_top h))) }
  let C := Multiplicative (ZMod (p ^ n))
  let E : (U.toSubgroup →ₜ* C) ≃ (π₁ᵉᵗ(xiW) →ₜ* C) :=
    { toFun χ := χ.comp (e : π₁ᵉᵗ(xiW) →ₜ* U.toSubgroup)
      invFun χ := χ.comp (e.symm : U.toSubgroup →ₜ* π₁ᵉᵗ(xiW))
      left_inv χ := ContinuousMonoidHom.ext fun t => congrArg χ (e.apply_symm_apply t)
      right_inv χ := ContinuousMonoidHom.ext fun t => congrArg χ (e.symm_apply_apply t) }
  exact (Nat.card_congr E).trans
    ((natCard_primePowerCharacters_oneBoundary_abelianCover M ε hg j hj hr xi W w xiW
       D (MulEquiv.refl D) p n).trans (congrArg (fun d => (p ^ n) ^ (1 + d * (2 * genusFF K F - 1)))
        hdegree))

private theorem natCard_primePowerCharacters_oneBoundary_of_secondDerivedKernel
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    {A : Type 1} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (π : π₁ᵉᵗ(xi) →ₜ* A) (hπ : Function.Surjective π)
    (hker : π.ker ≤ topDerivedTop (π₁ᵉᵗ(xi)) 2)
    (U : OpenNormalSubgroup A) (hU : Subgroup.closedCommutator A ≤ U.toSubgroup)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (U.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n))) =
      (p ^ n) ^ (1 + U.toSubgroup.index * (2 * genusFF K F - 1)) := by
  let B := ProCGroups.OpenNormalSubgroup.comap π.toMonoidHom π.continuous U
  have hB : Subgroup.closedCommutator (π₁ᵉᵗ(xi)) ≤ B.toSubgroup := by
    intro g hg
    exact hU (Subgroup.closedCommutator_map_le π ⟨g, hg, rfl⟩)
  let f : B.toSubgroup →ₜ* U.toSubgroup :=
    ProCGroups.ContinuousMonoidHom.restrictPreimage π U.toSubgroup
  have hf : Function.Surjective f :=
    ProCGroups.ContinuousMonoidHom.restrictPreimage_surjective π hπ _
  have hfirst : topDerivedTop (π₁ᵉᵗ(xi)) 1 ≤ B.toSubgroup :=
    (topDerivedTop_one_eq_closedCommutator _).le.trans hB
  have hbound : topDerivedTop (π₁ᵉᵗ(xi)) 2 ≤
      (Subgroup.closedCommutator B.toSubgroup).map B.toSubgroup.subtype := by
    simpa only [Nat.reduceSub, topDerivedTop_one_eq_closedCommutator] using
      topDerivedTop_le_openSubgroup_pred_map_of_first_le B.toOpenSubgroup
        (show 1 ≤ (2 : ℕ) by decide) hfirst
  have hfker : f.ker ≤ Subgroup.closedCommutator B.toSubgroup := by
    intro x hx
    have hxπ : π x.val = 1 := ProCGroups.ContinuousMonoidHom.restrictPreimage_eq_one_iff.mp hx
    obtain ⟨y, hy, hyx⟩ := hbound (hker hxπ)
    exact Subtype.ext hyx ▸ hy
  let : CompactSpace B.toSubgroup :=
    (ProCGroups.openSubgroup_isClosed B.toOpenSubgroup).isClosedEmbedding_subtypeVal.compactSpace
  let C := Multiplicative (ZMod (p ^ n))
  let precompose : (U.toSubgroup →ₜ* C) → (B.toSubgroup →ₜ* C) := fun χ => χ.comp f
  have hpre : Function.Bijective precompose := by
    constructor
    · intro χ ψ h
      ext t
      obtain ⟨x, rfl⟩ := hf t
      exact DFunLike.congr_fun h x
    · intro χ
      have hχ : f.ker ≤ χ.ker := by
        intro x hx
        change χ x = 1
        have hx' : TopologicalAbelianization.mk B.toSubgroup x = 1 :=
          TopologicalAbelianization.mk_eq_one_iff.mpr (hfker hx)
        calc
          χ x = TopologicalAbelianization.lift χ (TopologicalAbelianization.mk B.toSubgroup x) :=
            (TopologicalAbelianization.lift_apply_mk χ x).symm
          _ = 1 := by rw [hx', map_one]
      obtain ⟨ψ, hψ, _⟩ := existsUnique_continuous_factor_of_ker_le f hf χ hχ
      exact ⟨ψ, hψ⟩
  have hindex : B.toSubgroup.index = U.toSubgroup.index :=
    U.toSubgroup.index_comap_of_surjective hπ
  exact (Nat.card_congr (Equiv.ofBijective precompose hpre)).trans
    ((natCard_primePowerCharacters_oneBoundary_openNormal M ε hg j hj hr xi B hB p n).trans
      (congrArg (fun d => (p ^ n) ^ (1 + d * (2 * genusFF K F - 1))) hindex))

/-- The character count persists for abelian covers of the actual maximal
metabelian quotient of a once-punctured curve. -/
theorem natCard_primePowerCharacters_oneBoundary_maxMetabelian
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (U : OpenNormalSubgroup (MaxSolvQuot (π₁ᵉᵗ(xi)) 2))
    (hU : Subgroup.closedCommutator (MaxSolvQuot (π₁ᵉᵗ(xi)) 2) ≤ U.toSubgroup)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (U.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n))) =
      (p ^ n) ^ (1 + U.toSubgroup.index * (2 * genusFF K F - 1)) :=
  natCard_primePowerCharacters_oneBoundary_of_secondDerivedKernel M ε hg j hj hr xi
    (continuousToMaxSolvQuot (π₁ᵉᵗ(xi)) 2)
    (continuousToMaxSolvQuot_surjective (π₁ᵉᵗ(xi)) 2)
    (fun _ h => continuousToMaxSolvQuot_eq_one_iff.mp h) U hU p n

/-- The equivalent all-prime mixed presentation has the same character
count on every actual abelian cover. -/
theorem natCard_primePowerCharacters_oneBoundary_fullMetabelian
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (U : OpenNormalSubgroup (MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(xi)) Set.univ))
    (hU : Subgroup.closedCommutator
      (MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(xi)) Set.univ) ≤ U.toSubgroup)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (U.toSubgroup →ₜ* Multiplicative (ZMod (p ^ n))) =
      (p ^ n) ^ (1 + U.toSubgroup.index * (2 * genusFF K F - 1)) := by
  let G := π₁ᵉᵗ(xi)
  let π : G →ₜ* MixedAbelianProSigma.Quotient (G := G) Set.univ :=
    MixedAbelianProSigma.mk Set.univ
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : π.ker ≤ topDerivedTop G 2 := by
    change (QuotientGroup.mk' _).ker ≤ _
    rw [QuotientGroup.ker_mk', MixedAbelianProSigma.kernel_univ_eq_secondDerived]
  exact natCard_primePowerCharacters_oneBoundary_of_secondDerivedKernel
    M ε hg j hj hr xi π hπ hker U hU p n

end AnabelianGeometry.WeightFiltration
