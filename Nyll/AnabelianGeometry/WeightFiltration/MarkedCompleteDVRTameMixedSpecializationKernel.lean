/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GenericMixedFiniteSpecializationCriterion
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildProSigmaImage

/-! # The tame mixed specialization kernel over a marked complete DVR -/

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
/-- Over the marked strictly henselian complete model, the actual mixed
tame specialization has the finite quotient criterion and kernel formula. -/
theorem exists_markedCompleteDVR_tameMixedSpecialization_finiteCriterion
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
    ∀ (t : fiber (x ≫ g) ≅ fiber (y ≫ b)),
    let G := π₁ᵗ(M.toBase, j, y)
    ∀ (sigma : Set ℕ), p ∉ sigma →
    let Δ := MixedAbelianProSigma.Quotient (G := G) sigma
    let m₀ : G →ₜ* Δ := ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    let q := tameProjection M.toBase j y
    let a := fundamentalGroupHom b y
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let Δη := MixedAbelianProSigma.Quotient (G := Aut (fiber x)) sigma
    let mη : Aut (fiber x) →ₜ* Δη :=
      ⟨QuotientGroup.mk' (kernel sigma _), QuotientGroup.continuous_mk⟩
    ∃ (u : Aut (fiber (y ≫ b)) →ₜ* Δ) (sp : Δη →ₜ* Δ),
      u.comp a = m₀.comp q ∧ sp.comp mη = u.comp α ∧ Function.Surjective sp ∧
        FiniteSpecializationFactorCriterion sp ∧
        sp.ker = sInf {N : Subgroup Δη | ∃ U : OpenNormalSubgroup Δη, (U : Subgroup Δη) = N ∧
          (TopologicalAbelianization.map sp).ker ≤
            (TopologicalAbelianization.map U.quotientProj).ker} := by
  intro Vₛ b hInt hNorm hNoeth j hOpen hQc hQs hSquare ε D hPic hSmooth hProper
    J hFinite m i₀ hDistinct hRange k y t G sigma hpSigma Δ m₀ q a α Δη mη
  obtain ⟨r, rₚ, hr, hp, hC⟩ :=
    exists_markedCompleteDVR_firstStage_compactifications_with_primary_factor
      R p c I O hO x M e j hSquare hPic m i₀ hDistinct hRange t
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
      [Finite Q] [DiscreteTopology Q] (z : Aut (fiber y) →ₜ* Q)
      (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q))
      (hz : q.ker ≤ (Subgroup.closedCommutator Q).comap z.toMonoidHom) : q.ker ≤ z.ker := by
    let D := Subgroup.closedCommutator Q
    have hD : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) D :=
      HasOpenNormalBasisInClass.of_finite_discrete
        (FiniteGroupClass.sigmaGroup_quotientClosed sigma) hQ
    exact tameProjection_ker_le_of_proSigma_image M.toBase j p hpSigma D hD y z hz
  exact exists_genericMixedSpecialization_with_finiteCriterion
    R p c I O hO x y t hbd q hq sigma hpSigma hWild r rₚ hr hp hC

end AnabelianGeometry.WeightFiltration
