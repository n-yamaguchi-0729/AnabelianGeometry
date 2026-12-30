module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsPadicAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveGenusZeroBoundaryGeneration
public import Nyll.AnabelianGeometry.WeightFiltration.RationalBoundaryArithmeticEquivariance
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaEmbedding
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFRatFuncEqZeroAlgClosed

/-!
# Actual genus-zero Galois action on every abelian pro-p image

The original rational boundary action, full-roots cyclotomic calculation, and actual
genus-zero boundary generation imply the scalar action globally. Finite quotients supply
continuity of each comparison; no scalar-action assumption is introduced. The original
rational chart and rationality of every cusp are kept.
-/

public section

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale SchemeTheory EtaleFundamentalGroups.Inertia
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Completion
open scoped RatFunc
attribute [local instance] Polynomial.algebra

namespace AnabelianGeometry.WeightFiltration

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
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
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

local instance genusZeroScalarCurve : IsCurveOver K (RatFunc K) :=
  AlgebraicCurve.instIsCurveOverRatFunc K

local instance genusZeroScalarFiniteType : Algebra.EssFiniteType K (RatFunc K) := by
  let : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial K))
  exact Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)

include eC heC hproj hbase hj hfield Q in
/-- If all original cusps are rational in the displayed chart, the original
Galois action on every abelian pro-p image is multiplication by its actual
cyclotomic character. All boundary and global equivariance is derived. -/
theorem genusZero_rationalBoundary_galois_eq_cyclotomic_padicPower
    (hπ : DenseRange (eC.hom ≫ pullback.fst c (specMap k K)))
    (e0 : RatFunc k ≃+* C.functionField)
    (hchart : ∀ x : RatFunc k,
      (eC.hom ≫ pullback.fst c (specMap k K)).denseFieldMap hπ (e0 x) =
        M.ffEquiv (algebraMap (RatFunc k) (RatFunc K) x))
    (hrational : ∀ v : M.openBoundaryPlaces j, ∃ V : Place k (RatFunc k),
      V.IsRational ∧ ∀ x : RatFunc k,
        v.val.ord (algebraMap (RatFunc k) (RatFunc K) x) = V.ord x)
    (ell : ℕ) [Fact ell.Prime]
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup ell) A) :
    let xi := Spec.map (CommRingCat.ofHom
      (algebraMap (pullback (specMap k K) (i ≫ c)).functionField Ω)) ≫
        (pullback (specMap k K) (i ≫ c)).fromSpecStalk
          (genericPoint (↑(pullback (specMap k K) (i ≫ c)) : Type))
    ∀ (φ : TopologicalAbelianization (Aut (fiber xi)) →ₜ* A)
      (σ : K ≃ₐ[k] K) (x : TopologicalAbelianization (Aut (fiber xi))),
      φ (geometricAbelianGaloisAction k K U (i ≫ c) xi σ x) =
        padicPowerHom ell hA (φ x)
          (Multiplicative.ofAdd (cyclotomicCharacter K ell σ.toRingEquiv : ℤ_[ell])) := by
  intro xi φ σ x
  apply hA.eq_of_forall_openNormalSubgroupInClass_quotient_eq
  intro V
  let q := V.quotientProj
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp V.property.2
  have hkill (y : A ⧸ (V.val : Subgroup A)) : y ^ ell ^ n = 1 := by
    rw [← hn]
    exact pow_card_eq_one'
  let exponent := ((cyclotomicCharacter K ell σ.toRingEquiv : ℤ_[ell]).toZModPow n).val
  let leftMap : TopologicalAbelianization (Aut (fiber xi)) →ₜ*
      A ⧸ (V.val : Subgroup A) :=
    q.comp (φ.comp (ContinuousMonoidHom.ofClass
      (geometricAbelianGaloisContinuousAut k K U (i ≫ c) xi σ)))
  let rightMap : TopologicalAbelianization (Aut (fiber xi)) →ₜ*
      A ⧸ (V.val : Subgroup A) :=
    { toMonoidHom := (powMonoidHom exponent).comp (q.comp φ).toMonoidHom
      continuous_toFun := (q.continuous.comp φ.continuous).pow exponent }
  have hmaps : leftMap = rightMap := by
    apply continuousMonoidHom_eq_of_boundaryInertia_of_genus_zero M j hj hfield Q
      (genusFF_ratFunc_eq_zero_of_isAlgClosed K) leftMap rightMap
    intro v a ha
    obtain ⟨t, ht⟩ := (boundaryPlaceInertiaLift_range M j hj hfield Q v).ge ha
    subst a
    obtain ⟨W, hW, hord⟩ := hrational v
    have hboundary := rational_boundaryPlaceInertiaHom_arithmetic_equivariance
      k K c i M eC heC j hj hproj hbase hfield Q hπ e0 hchart W hW v hord σ t
    have hfinite := primeToRoots_finite_coefficient_eq_pow K K ell
      ((q.comp φ).comp (boundaryPlaceInertiaHom M j hj hfield Q v)) n hkill
        σ.toRingEquiv t
    exact (congrArg (q.comp φ) hboundary).trans hfinite
  change q (φ (geometricAbelianGaloisAction k K U (i ≫ c) xi σ x)) =
    q (padicPowerHom ell hA (φ x)
      (Multiplicative.ofAdd (cyclotomicCharacter K ell σ.toRingEquiv : ℤ_[ell])))
  rw [map_padicPowerHom_eq_finite_power ell hA q (φ x) n (hkill (q (φ x)))]
  exact DFunLike.congr_fun hmaps x

end AnabelianGeometry.WeightFiltration
