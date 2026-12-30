/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRFirstStagePrimaryFactor
public import Nyll.AnabelianGeometry.WeightFiltration.FirstStageClosedPrimeToComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFullPullbackModel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FirstStageAbelianPullbackComparison

/-! # Closed-fibre comparison on the actual first-stage covers -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.Abelian ProCGroups.ProC

open MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The closed-fibre comparison on the actual compactification of a
finite quotient of the relative abelian lift. -/
theorem abelianProSigmaMap_closedFirstStage_bijective
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of R)) (O : C.Opens) [Nonempty O]
    (hbd : ((Set.range O.ι)ᶜ).Nonempty)
    [Nonempty (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)] :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let b := pullback.snd s (O.ι ≫ c)
    ∀ [ConnectedSpace (pullback s (O.ι ≫ c) : Scheme)]
      {Ω : Type} [Field Ω] [IsSepClosed Ω]
      (y : Spec (.of Ω) ⟶ pullback s (O.ι ≫ c))
      {A Q : Type 1} [CommGroup A] [TopologicalSpace A]
      [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Finite Q] [DiscreteTopology Q]
      (r : π₁ᵉᵗ(y ≫ b) →ₜ* A)
      (_ : HasSmoothProperQuotientCompactifications c O (y ≫ b) r)
      (v : A →ₜ* TopologicalAbelianization Q) (_ : Function.Surjective v)
      (q : π₁ᵉᵗ(y) →ₜ* Q)
      (sigma : Set ℕ) (_ : p ∉ sigma),
    let α := fundamentalGroupHom b y
    let a := v.comp r
    ∀ (h : a.comp α = (TopologicalAbelianization.mkₜ Q).comp q),
      Function.Surjective (a.comp α) →
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap α q a h)) := by
  intro s b hConn Ω hField hSep y A Q hA hAT hQ hQT hQG hQF hQD r hC v hv q
    sigma hpSigma α a h ha
  have : Nonempty (pullback s (O.ι ≫ c) : Scheme) := hConn.toNonempty
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  let : DiscreteTopology (TopologicalAbelianization Q) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  obtain ⟨V, hV, w, Z, n, i, I, hZ, hstab, hNorm, hFin, hPB, hOpen, hRange,
    hSmooth, hProper, hConn, hEtale⟩ :=
    hC (TopologicalAbelianization Q) v hv
  obtain ⟨N, hTarget, hIso⟩ :=
    exists_openNormalPullbackModel_of_surjective_quotient b y a ha V hV w hstab
  subst V
  let : IsIso N.inclusion := hIso
  let : IsGalois N.targetCover := hV
  let : IsGalois N.sourceCover := N.sourceIsGalois
  have hCompare := (abelianProSigmaMap_firstStage_fibres_bijective
    (L := L) R p c O hbd N.targetCover n i hPB I hRange sigma hpSigma).1
    N.sourceCover (asIso N.inclusion) N.geometricPoint
  exact abelianProSigmaMap_relativeFirstStage_bijective_of_cover b y q a h sigma N hCompare

end AnabelianGeometry.WeightFiltration
