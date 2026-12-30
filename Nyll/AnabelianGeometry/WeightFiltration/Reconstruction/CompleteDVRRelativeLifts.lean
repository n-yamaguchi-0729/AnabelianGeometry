/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompleteDVRClosedComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperCompleteRelativeLifts
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRMixedFibreComparison
public import Nyll.EtaleFundamentalGroups.Tame.EmptyBoundaryTameComparison

/-! # Relative specializations with a possibly empty split boundary -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Kummer EtaleFundamentalGroups.Tame NeronModelInfra GoodReductionJacobian
open ProCGroups ProCGroups.Abelian ProCGroups.ProC MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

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
/-- The same relative specialization data are obtained from the Picard
comparison at a mark, or from proper base change in the absence of marks. -/
theorem exists_completeDVR_relativeLifts_of_splitSections
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c s)
    (J : W ≅ Limits.pullback η (O.ι ≫ c)) (a : W ⟶ (O : Scheme)) (ha : a = J.hom ≫ g) :
    let Vₛ := Limits.pullback s (O.ι ≫ c)
    let b : Vₛ ⟶ (O : Scheme) := Limits.pullback.snd s (O.ι ≫ c)
    ∀ [IsIntegral Vₛ] [IsNormalIntegral Vₛ] [IsLocallyNoetherian Vₛ]
      (j : Vₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j],
    b ≫ O.ι = j ≫ e.hom ≫ Limits.pullback.fst c s →
    ∀ {T : Type} [Finite T] (m : T → SchemeHomOver (𝟙 (Spec (.of R))) c),
    (∀ i₀ : T, ∃ D : RelativePic0Designation R c,
      Nonempty (RelPicard.RepresentsRelSubPic c (m i₀) (RelPicard.algEquivZeroCut c (m i₀)) D) ∧
      Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase) →
    (∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val)) →
    (Set.range O.ι)ᶜ = ⋃ i, Set.range (m i).val →
    let k := SeparableClosure Vₛ.functionField
    let y : Spec (.of k) ⟶ Vₛ := Vₛ.genericExtensionMorphism k
    ∀ (t : fiber (x ≫ a) ≅ fiber (y ≫ b)),
    let G := π₁ᵗ(M.toBase, j, y)
    let q := tameProjection M.toBase j y
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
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
      (∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* Δ,
        (u'.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q ∧
          (TopologicalAbelianization.mkₜ Δ).comp u' =
            (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r) → u' = u) := by
  intro Vₛ b hInt hNorm hNoeth j hOpen hQc hQs hSquare T hFinite m hPic
    hDistinct hRange k y t G q α sigma hpSigma Δ Δη
  by_cases hT : Nonempty T
  · obtain ⟨i₀⟩ := hT
    obtain ⟨D, ⟨hD⟩, hSmooth, hProper, _⟩ := hPic i₀
    obtain ⟨r, rₚ, u, sp, hr, hp, _, hu, hAb, hsp, hSurj, hFin, hf, hProP, hKer, hSq, _,
      hUnique⟩ := exists_markedCompleteDVR_mixedAndAbelianSpecialization_of_sourceIso
        R p c I O hO x M e J a ha j hSquare (ε := m i₀) (D := D) hD m i₀
        hDistinct hRange t sigma hpSigma
    exact ⟨r, rₚ, u, sp, hr, hp, hu, hAb, hsp, hSurj, hFin, hf, hProP, hKer, hSq, hUnique⟩
  have hTop : O = ⊤ := by
    apply top_unique
    intro z _
    change z ∈ (O : Set C)
    rw [← Scheme.Opens.range_ι]
    by_contra hz
    have hz' : z ∈ (Set.range O.ι)ᶜ := hz
    rw [hRange] at hz'
    obtain ⟨v, _⟩ := Set.mem_iUnion.mp hz'
    exact hT ⟨v⟩
  let : IsIso O.ι := by
    rw [hTop]
    exact (Scheme.topIso C).isIso_hom
  let : IsClosedImmersion s :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  let : IsIso j := closedChart_isIso_of_eq_top c s O hTop e j hSquare
  have hq : Function.Bijective q :=
    tameProjection_bijective_of_surjective_open M.toBase j (asIso j).hom.homeomorph.surjective y
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  let : MorphismProperty.RespectsIso (@GeometricallyConnected : MorphismProperty Scheme) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let : GeometricallyConnected (O.ι ≫ c) :=
    (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected O.ι c).mpr
      (AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c)
  exact exists_properComplete_relativeLifts (↥R) E L p (O.ι ≫ c) O.ι J a ha x y q hq
    sigma hpSigma t

end AnabelianGeometry.WeightFiltration
