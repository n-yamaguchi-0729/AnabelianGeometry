/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRFirstStageCompactification
public import Nyll.AnabelianGeometry.WeightFiltration.FirstStageClosedPrimeToComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFullPullbackModel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FirstStageAbelianPullbackComparison
public import Nyll.ProCGroups.Abelian.SigmaMixedLiftFromFiniteStages

/-! # The relative lift of tame mixed monodromy on the closed fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Kummer EtaleFundamentalGroups.Tame NeronModelInfra GoodReductionJacobian
open ProCGroups ProCGroups.Abelian ProCGroups.ProC MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
variable [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c))

local notation "g" => Limits.pullback.snd η (O.ι ≫ c)

include I hO p in
/-- The mixed tame monodromy of the original closed fibre extends to the
relative open. Its abelianization comes from the same relative abelian lift.
The proof lifts each finite quotient over its actual compactified first stage. -/
theorem exists_markedCompleteDVR_relativeTameMixedLift
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c s) :
    let Vₛ := Limits.pullback s (O.ι ≫ c)
    let b : Vₛ ⟶ (O : Scheme) := Limits.pullback.snd s (O.ι ≫ c)
    ∀ [IsIntegral Vₛ] [IsNormalIntegral Vₛ] [IsLocallyNoetherian Vₛ]
      (j : Vₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j],
    b ≫ O.ι = j ≫ e.hom ≫ Limits.pullback.fst c s →
    ∀ {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c},
    RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D →
    ∀ [Smooth D.toBase] [IsProper D.toBase]
      {J : Type} [Finite J] (m : J → SchemeHomOver (𝟙 (Spec (.of R))) c), J →
    (∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val)) →
    (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val →
    let k := SeparableClosure Vₛ.functionField
    let y : Spec (.of k) ⟶ Vₛ := Vₛ.genericExtensionMorphism k
    (fiber (x ≫ g) ≅ fiber (y ≫ b)) →
    let G := π₁ᵗ(M.toBase, j, y)
    ∀ (sigma : Set ℕ), p ∉ sigma →
    let Δ := MixedAbelianProSigma.Quotient (G := G) sigma
    let m₀ : G →ₜ* Δ := ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    let q := tameProjection M.toBase j y
    let a := fundamentalGroupHom b y
    ∃ (r : Aut (fiber (y ≫ b)) →ₜ* TopologicalAbelianization G)
      (u : Aut (fiber (y ≫ b)) →ₜ* Δ),
      (∀ v : Aut (fiber y), r (a v) = TopologicalAbelianization.mk G (q v)) ∧
      u.comp a = m₀.comp q ∧
      (TopologicalAbelianization.mkₜ Δ).comp u =
        (TopologicalAbelianization.map m₀).comp r := by
  intro Vₛ b hInt hNorm hNoeth j hOpen hQc hQs hSquare ε D hPic hSmooth hProper
    J hFinite m i₀ hDistinct hRange k y t G sigma hpSigma Δ m₀ q a
  have hLift := exists_markedCompleteDVR_firstStage_compactifications
    R p c I O hO x M e j hSquare hPic m i₀ hDistinct hRange t
  obtain ⟨r, hr, hC⟩ := hLift
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  have ht : Function.Surjective q := tameProjection_surjective M.toBase j y
  have hbd : ((Set.range O.ι)ᶜ).Nonempty := by
    let z := IsLocalRing.closedPoint (↥R)
    refine ⟨(m i₀).val z, ?_⟩
    rw [hRange]
    exact Set.mem_iUnion.mpr ⟨i₀, z, rfl⟩
  have hFin := existsUnique_relativeMixedLift_of_finiteStages sigma a q ht r hr
  have hStage : ∀ {Q : Type 1} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Finite Q] [DiscreteTopology Q] (v : G →ₜ* Q), Function.Surjective v →
      Function.Bijective (AbelianProSigmaQuotient.map sigma
        (relativeFirstStageMap a (v.comp q) ((TopologicalAbelianization.map v).comp r)
          (finiteAbelianLift_comp a q r hr v))) := by
    intro Q hQGrp hQTop hQTopGrp hQFin hQDisc v hv
    let A := TopologicalAbelianization Q
    let : DiscreteTopology A := QuotientGroup.discreteTopology (isOpen_discrete _)
    let v' := TopologicalAbelianization.map v
    have hv' : Function.Surjective v' := by
      intro w
      obtain ⟨z, rfl⟩ := TopologicalAbelianization.surjective_mk Q w
      obtain ⟨γ, rfl⟩ := hv z
      exact ⟨TopologicalAbelianization.mk G γ, rfl⟩
    let m' := v'.comp r
    have hm' : m'.comp a = (TopologicalAbelianization.mkₜ Q).comp (v.comp q) :=
      finiteAbelianLift_comp a q r hr v
    have hu : Function.Surjective (m'.comp a) := hm'.symm ▸
      ((TopologicalAbelianization.surjective_mk Q).comp (hv.comp ht))
    obtain ⟨V, hV, w, Z, n, i, I', hZ, hstab, hNorm, hFin, hPB, hOpen, hRange',
      hSmooth, hProper, hConn, hBd⟩ := hC A v' hv'
    obtain ⟨N, hTarget, hIso⟩ :=
      exists_openNormalPullbackModel_of_surjective_quotient b y m' hu V hV w hstab
    subst V
    let : IsIso N.inclusion := hIso
    let : IsGalois N.targetCover := hV
    let : IsGalois N.sourceCover := N.sourceIsGalois
    have hCompare := abelianProSigmaMap_firstStage_closed_bijective
      (L := L) R p c O hbd N.targetCover n i hPB I' hRange'
      N.sourceCover (asIso N.inclusion) N.geometricPoint sigma hpSigma
    exact abelianProSigmaMap_relativeFirstStage_bijective_of_cover b y (v.comp q) m'
      hm' sigma N hCompare
  obtain ⟨u, hu, _⟩ := hFin hStage
  exact ⟨r, u, hr, hu.1, hu.2⟩

end AnabelianGeometry.WeightFiltration
