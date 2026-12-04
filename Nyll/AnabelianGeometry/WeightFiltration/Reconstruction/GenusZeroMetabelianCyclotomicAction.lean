module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenusZeroCyclotomicAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianAbelianAction

/-! # Actual genus-zero metabelian arithmetic conjugation is cyclotomic on abelianization

Every arithmetic element, with its original Galois label, acts by the actual
cyclotomic character on the original abelian projection of the geometric
metabelian quotient. The proof combines the original rational boundary action,
genus-zero generation, and the actual arithmetic kernel comparison.
-/

public section

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale SchemeTheory EtaleFundamentalGroups.Inertia
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Completion
open ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc
attribute [local instance] Polynomial.algebra proCResidualCore_isClosed
  residualQuotient_totallyDisconnectedSpace

namespace AnabelianGeometry.WeightFiltration

local instance compactGenusZeroActionKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

local instance genusZeroActionAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

variable
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C)


variable
    [IsIntegral (Limits.pullback (specMap k K) (i ≫ c))] [CompactSpace ↑(Limits.pullback (specMap
      k K) (i ≫ c))]
    (M : CurveModel K (RatFunc K))
    (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : (Limits.pullback (specMap k K) (i ≫ c)) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) = pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    [Algebra (RatFunc K) (Limits.pullback (specMap k K) (i ≫ c)).functionField]
    (hfield : algebraMap (RatFunc K) (Limits.pullback (specMap k K) (i ≫ c)).functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [Algebra (RatFunc K) Ω]
    [IsScalarTower (RatFunc K) (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (Limits.pullback (specMap k K) (i ≫ c)).functionField Ω]
      [IsSepClosure (RatFunc K) Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, @IsScalarTower p.val.toValuationSubring (RatFunc K) Ω
      (inferInstance : Algebra p.val.toValuationSubring (RatFunc K)).toSMul
      inferInstance inferInstance]
    [Algebra K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]


variable [IsIntegral C]

local instance genusZeroMetabelianScalarCurve : IsCurveOver K (RatFunc K) :=
  AlgebraicCurve.instIsCurveOverRatFunc K

local instance genusZeroMetabelianScalarFiniteType : Algebra.EssFiniteType K (RatFunc K) := by
  let : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial K))
  exact Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)


include eC heC hproj hbase hj hfield Q in
/-- Original arithmetic conjugation on the actual genus-zero geometric pro-p
metabelian quotient has the actual cyclotomic abelian action; no scalar premise. -/
theorem genusZero_geometricMetabelianConjugation_abelian_cyclotomic
    (hπ : DenseRange (eC.hom ≫ pullback.fst c (specMap k K)))
    (e0 : RatFunc k ≃+* C.functionField)
    (hchart : ∀ x : RatFunc k,
      (eC.hom ≫ pullback.fst c (specMap k K)).functionFieldMap hπ (e0 x) =
        M.ffEquiv (algebraMap (RatFunc k) (RatFunc K) x))
    (hrational : ∀ v : M.openBoundaryPlaces j, ∃ V : Place k (RatFunc k),
      V.IsRational ∧ ∀ x : RatFunc k,
        v.val.ord (algebraMap (RatFunc k) (RatFunc K) x) = V.ord x)
    (ell : ℕ) [Fact ell.Prime] :
    let xi := Spec.map (CommRingCat.ofHom
      (algebraMap (pullback (specMap k K) (i ≫ c)).functionField Ω)) ≫
        (pullback (specMap k K) (i ≫ c)).fromSpecStalk
          (genericPoint (↑(pullback (specMap k K) (i ≫ c)) : Type))
    let G := Aut (fiber xi)
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let hP : HasPGroupOpenNormalBasis ell P :=
      proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation ell)
    let hA := abelianization_hasPGroupOpenNormalBasis P ell hP
    let q := arithmeticFundamentalGroupHom k K (i ≫ c)
      (xi ≫ pullback.snd (specMap k K) (i ≫ c))
    ∀ (γ : ArithmeticProPMetabelianQuotient ell q) (z : MaxSolvQuot P 2),
      metabelianAbelianProjection P
          (geometricProPMetabelianConjugation k K U (i ≫ c) xi ell γ z) =
        padicPowerHom ell hA (metabelianAbelianProjection P z)
          (Multiplicative.ofAdd (cyclotomicCharacter K ell
            (arithmeticProPMetabelianProjection ell q γ).toRingEquiv : ℤ_[ell])) := by
  intro xi G P hP hA q γ z
  let π : G →ₜ* P := ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup ell) G)
  let σ := arithmeticProPMetabelianProjection ell q γ
  apply geometricProPMetabelianConjugation_abelian_of_scalar k K U (i ≫ c) xi ell γ
    (ContinuousMonoidHom.id _) (fun a => padicPowerHom ell hA a
      (Multiplicative.ofAdd (cyclotomicCharacter K ell σ.toRingEquiv : ℤ_[ell])))
  intro x
  exact genusZero_rationalBoundary_galois_eq_cyclotomic_padicPower k K c i M eC heC
    j hj hproj hbase hfield Q hπ e0 hchart hrational ell hA
      (TopologicalAbelianization.map π) σ x

end AnabelianGeometry.WeightFiltration
