/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRFirstStagePrimaryFactor
public import Nyll.AnabelianGeometry.WeightFiltration.FirstStageClosedPrimeToComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.BasePointStabilizer
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFullPullbackModel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FirstStageAbelianPullbackComparison
public import Nyll.ProCGroups.Abelian.SigmaMixedFirstStageIso

/-! # Generic comparison on the actual first-stage covers -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.Abelian ProCGroups.ProC

open MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- A finite quotient of the relative abelian lift gives the original generic
first-stage comparison after transport along the chosen path. -/
theorem abelianProSigmaMap_genericFirstStage_bijective
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of R)) (O : C.Opens) [Nonempty O]
    (hbd : ((Set.range O.ι)ᶜ).Nonempty)
    [Nonempty (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    [ConnectedSpace (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap R L) (O.ι ≫ c))
    (y : Spec (.of Λ) ⟶ (O : Scheme))
    (t : fiber (x ≫ pullback.snd (Spec.algebraMap R L) (O.ι ≫ c)) ≅ fiber y)
    {A Q : Type 1} [CommGroup A] [TopologicalSpace A]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Finite Q] [DiscreteTopology Q]
    (r : π₁ᵉᵗ(y) →ₜ* A) (hC : HasSmoothProperQuotientCompactifications c O y r)
    (v : A →ₜ* TopologicalAbelianization Q) (hv : Function.Surjective v)
    (q : π₁ᵉᵗ(x) →ₜ* Q)
    (sigma : Set ℕ) (hpSigma : p ∉ sigma) :
    let g := pullback.snd (Spec.algebraMap R L) (O.ι ≫ c)
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let a := v.comp r
    ∀ (h : a.comp α = (TopologicalAbelianization.mkₜ Q).comp q),
      Function.Surjective (a.comp α) →
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap α q a h)) := by
  intro g α a h ha
  have : Nonempty (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme) :=
    ConnectedSpace.toNonempty
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  let e := continuousConjAut t
  let a₀ := a.comp (ContinuousMonoidHom.ofClass e)
  let : DiscreteTopology (TopologicalAbelianization Q) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  obtain ⟨V, hV, w, Z, n, i, I, hZ, hstab, hNorm, hFin, hPB, hOpen, hRange,
    hSmooth, hProper, hConn, hEtale⟩ :=
    hC (TopologicalAbelianization Q) v hv
  let w₀ := t.inv.app V w
  have hstab₀ : MulAction.stabilizer π₁ᵉᵗ(x ≫ g) w₀ = a₀.ker := by
    rw [stabilizer_basepoint_inverse t V w, hstab]
    rfl
  obtain ⟨N, hTarget, hIso⟩ :=
    exists_openNormalPullbackModel_of_surjective_quotient g x a₀ ha V hV w₀ hstab₀
  subst V
  let : IsIso N.inclusion := hIso
  let : IsGalois N.targetCover := hV
  let : IsGalois N.sourceCover := N.sourceIsGalois
  have hCompare := (abelianProSigmaMap_firstStage_fibres_bijective
    (L := L) R p c O hbd N.targetCover n i hPB I hRange sigma hpSigma).2
    N.sourceCover (asIso N.inclusion) N.geometricPoint
  exact abelianProSigmaMap_relativeFirstStage_bijective_of_targetIso
    (fundamentalGroupHom g x) e q a h sigma
    (abelianProSigmaMap_relativeFirstStage_bijective_of_cover g x q a₀ h sigma N hCompare)

end AnabelianGeometry.WeightFiltration
