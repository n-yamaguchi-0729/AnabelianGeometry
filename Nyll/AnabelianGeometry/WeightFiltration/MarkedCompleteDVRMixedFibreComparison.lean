/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRTameMixedSpecializationKernel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRSourceComparison
public import Nyll.AnabelianGeometry.WeightFiltration.RelativeMixedSpecializationSourceIso
public import Nyll.AnabelianGeometry.WeightFiltration.GenericMixedFiniteSpecializationCriterion
public import Nyll.ProCGroups.Abelian.SigmaExactSequence

/-! # The mixed and abelian specializations of the same marked geometric fibre -/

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
  {C W : Scheme} [ConnectedSpace W] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ W)

local notation "g" => Limits.pullback.snd η (O.ι ≫ c)

include I hO p in
/-- The relative lift and the compactifications determining it are retained
with the full abelian and mixed specialization maps. -/
theorem exists_markedCompleteDVR_mixedAndAbelianSpecialization_of_sourceIso
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c s)
    (J : W ≅ Limits.pullback η (O.ι ≫ c)) (a : W ⟶ (O : Scheme)) (ha : a = J.hom ≫ g) :
    let Vₛ := Limits.pullback s (O.ι ≫ c)
    let b : Vₛ ⟶ (O : Scheme) := Limits.pullback.snd s (O.ι ≫ c)
    ∀ [IsIntegral Vₛ] [IsNormalIntegral Vₛ] [IsLocallyNoetherian Vₛ]
      (j : Vₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j],
    b ≫ O.ι = j ≫ e.hom ≫ Limits.pullback.fst c s →
    ∀ {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c},
    RelPicard.RepresentsRelSubPic c ε (RelPicard.algEquivZeroCut c ε) D →
    ∀ [Smooth D.toBase] [IsProper D.toBase]
      {T : Type} [Finite T] (m : T → SchemeHomOver (𝟙 (Spec (.of R))) c), T →
    (∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val)) →
    (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val →
    let k := SeparableClosure Vₛ.functionField
    let y : Spec (.of k) ⟶ Vₛ := Vₛ.genericExtensionMorphism k
    ∀ (t : fiber (x ≫ a) ≅ fiber (y ≫ b)),
    let G := π₁ᵗ(M.toBase, j, y)
    let q := tameProjection M.toBase j y
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    ∀ (sigma : Set ℕ), p ∉ sigma →
    let Δ := MixedAbelianProSigma.Quotient (G := G) sigma
    let Δη := MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma
    ∃ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G)
      (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ) (sp : Δη →ₜ* Δ),
      (∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v)) ∧
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) ∧
      HasSmoothProperQuotientCompactifications c O (y ≫ b) r ∧
      u.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q ∧
      (TopologicalAbelianization.mkₜ Δ).comp u =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r ∧
      sp.comp (MixedAbelianProSigma.mk sigma) = u.comp α ∧
      Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp ∧
      let f := TopologicalAbelianization.lift (r.comp α)
      Function.Surjective f ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker ∧
      f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ)
        (TopologicalAbelianization (π₁ᵉᵗ(x))) ∧
      (TopologicalAbelianization.map sp).comp
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp f ∧
      sp.ker = sInf {N : Subgroup Δη | ∃ U : OpenNormalSubgroup Δη, (U : Subgroup Δη) = N ∧
        (TopologicalAbelianization.map sp).ker ≤
          (TopologicalAbelianization.map U.quotientProj).ker} ∧
      (∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* Δ,
        (u'.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q ∧
          (TopologicalAbelianization.mkₜ Δ).comp u' =
            (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r) → u' = u) := by
  intro Vₛ b hInt hNorm hNoeth j hOpen hQc hQs hSquare ε D hPic hSmooth hProper
    T hFinite m i₀ hDistinct hRange k y t G q α sigma hpSigma Δ Δη
  let : ConnectedSpace (Limits.pullback η (O.ι ≫ c) : Scheme) :=
    J.hom.homeomorph.connectedSpace_iff.mp (inferInstance : ConnectedSpace W)
  let x' := x ≫ J.hom
  let t' := relativePathOfSourceIso J a g ha x (y ≫ b) t
  obtain ⟨r, rₚ, hr, hp, hC⟩ :=
    exists_markedCompleteDVR_firstStage_compactifications_with_primary_factor
      R p c I O hO x' M e j hSquare hPic m i₀ hDistinct hRange t'
  have hbd : ((Set.range O.ι)ᶜ).Nonempty := by
    let z := IsLocalRing.closedPoint (↥R)
    refine ⟨(m i₀).val z, ?_⟩
    rw [hRange]
    exact Set.mem_iUnion.mpr ⟨i₀, z, rfl⟩
  let : Nonempty I.subscheme := by
    rw [Scheme.Opens.range_ι, hO, compl_compl, ← I.range_subschemeι] at hbd
    obtain ⟨_, z, _⟩ := hbd
    exact ⟨z⟩
  let : GeometricallyConnected c := by
    constructor
    intro K _ z Z fst snd hPB
    let : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral z fst snd hPB
    infer_instance
  have hq : Function.Surjective q := tameProjection_surjective M.toBase j y
  have hWild (Q : Type 1) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Finite Q] [DiscreteTopology Q] (z : π₁ᵉᵗ(y) →ₜ* Q)
      (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q))
      (hz : q.ker ≤ (Subgroup.closedCommutator Q).comap z.toMonoidHom) : q.ker ≤ z.ker := by
    let Λ := Subgroup.closedCommutator Q
    have hΛ : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) Λ :=
      HasOpenNormalBasisInClass.of_finite_discrete
        (FiniteGroupClass.sigmaGroup_quotientClosed sigma) hQ
    exact tameProjection_ker_le_of_proSigma_image M.toBase j p hpSigma Λ hΛ y z hz
  obtain ⟨u, s', hu, hs', hsurj, hAbRel, hUnique⟩ :=
    exists_genericMixedSpecialization_of_compactifications_with_abelianization
      R p c I O hO x' y t' hbd q hq sigma hpSigma r rₚ hr hp hC
  have hfin := finiteSpecializationFactorCriterion_of_relativeLift
    R p c O x' y t' hbd q hq sigma hpSigma hWild r rₚ hr hp hC u s' hu hs' hsurj hAbRel
  let α' := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t')).comp
    (fundamentalGroupHom g x')
  have hAb := abelianizationMap_specialization_comp
    (MixedAbelianProSigma.mk sigma) (MixedAbelianProSigma.mk sigma) α' u s' hs' r hAbRel
  obtain ⟨sp, hsp, hSurj, hFin, hSquareAb, hKernel⟩ :=
    exists_relativeMixedSpecialization_of_sourceIso J a g ha x (y ≫ b) t
      sigma r u s' hsurj hfin hAb hs'
  obtain ⟨hAbSurj, hProP, hPrimeTo⟩ :=
    relativeAbelianSpecialization_primaryKernel_of_sourceIso R p c I O hO x y
      J a ha t M.toBase j r rₚ hr hp
  exact ⟨r, rₚ, u, sp, hr, hp, hC, hu, hAbRel, hsp, hSurj, hFin, hAbSurj, hProP,
    hPrimeTo, hSquareAb, hKernel, hUnique⟩

end AnabelianGeometry.WeightFiltration
