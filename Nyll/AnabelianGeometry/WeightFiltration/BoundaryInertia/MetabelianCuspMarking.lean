/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspLiftRecognition

public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspAbsoluteImage

/-! # Arithmetic markings of the original metabelian cusp lifts -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open IsDedekindDomain
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Completion
open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia AnabelianGeometry.GeometricFundamentalGroup
open scoped Pointwise
open KummerTheory

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  normalizationInertiaImageAction normalizationCommAlgGaloisAction

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C X : Scheme} [IsIntegral C] [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : X ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsNormalIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsLocallyNoetherian (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [ConnectedSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [CompactSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [Algebra κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [IsCurveOver κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [Algebra.EssFiniteType κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [IsAlgClosed Ω]
    [Algebra (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [IsSepClosure (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsScalarTower κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    (M : CurveModel κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField)
    (Miso : M.C ≅ pullback c (specMap k κ))
    (hMiso : Miso.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : (pullback (specMap k κ) (i ≫ c) : Scheme) ⟶ M.C) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (hfield : algebraMap (pullback (specMap k κ) (i ≫ c) : Scheme).functionField
      (pullback (specMap k κ) (i ≫ c) : Scheme).functionField =
       (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (hproj : j ≫ Miso.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))
    (Q : ∀ s : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Q s).IsMaximal]
    (p : ℕ) [Fact p.Prime]

local notation "Y" => (pullback (specMap k κ) (i ≫ c) : Scheme)
local notation "ξY" => Scheme.genericExtensionMorphism Y Ω
local notation "u" => pullback.snd (specMap k κ) (i ≫ c)
local notation "Δ" => π₁ᵉᵗ(ξY)
local notation "P" => Δ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ
local notation "Gₘ" => MaxSolvQuot P 2
local notation "q" => arithmeticFundamentalGroupHom k κ (i ≫ c) (ξY ≫ u)
local notation "r" => arithmeticProPMetabelianProjection p q
local notation "e" => geometricProPMetabelianKernelEquiv k κ X (i ≫ c) ξY p
local notation "π" => (ContinuousMonoidHom.quotientMk
  (proCResidualCore (FiniteGroupClass.pGroup p) Δ))
local instance coverOrbitsGeometricTDS : TotallyDisconnectedSpace Gₘ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (topDerivedTop_isClosedInst (G := P) (m := 2))

local instance coverOrbitsKernelTDS : TotallyDisconnectedSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.totallyDisconnectedSpace

local instance coverOrbitsKernelCompact : CompactSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.compactSpace

local notation "hG" => proPMetabelian_hasPGroupOpenNormalBasis p Δ
local notation "hP" => HasOpenNormalBasisInClass.of_surjective
  (FiniteGroupClass.pGroup_formation p) hG (ContinuousMonoidHom.toContinuousMonoidHom e)
    (ContinuousMulEquiv.surjective e)

local notation "I" => criterionCuspKernel k κ c i M j hj hfield Q p

local notation "A" => ArithmeticProPMetabelianQuotient p q
local notation "K" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom r)
local notation "m" => MonoidHom.comp (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv e))
  (ContinuousMonoidHom.toMonoidHom (proPMetabelianMk p Δ))
local notation "β" => arithmeticProPMetabelianMk p q
local notation "q₀" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom (fundamentalGroupHom u ξY))
  (absoluteGenericGaloisToFundamentalGroup Y Ω)
local notation "b₀" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom β) q₀

omit [Field.FG k] [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y]
  [IsCurveOver κ (Y).functionField] [Algebra.EssFiniteType κ (Y).functionField]
  [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  [IsScalarTower κ (Y).functionField Ω] [QuasiCompact j] [QuasiSeparated j] in
/-- The absolute generic inertia maps to the actual marked lift in the
retained arithmetic group. -/
theorem criterion_cuspMark_absoluteImage (s : M.openBoundaryPlaces j) :
    let J := fun t : M.openBoundaryPlaces j => (I t).toSubgroup
    (arithmeticCuspMark K J s).val =
      ((Q s).inertia Gal(Ω/(Y).functionField)).map b₀ := by
  intro family
  let G := genericPlaceInertia Y s.val (Q s)
  let J := (Q s).inertia Gal(Ω/(Y).functionField)
  let S := absoluteGenericGaloisToFundamentalGroup Y Ω
  let u₀ := (fundamentalGroupHom u ξY).toMonoidHom
  let β₀ := (β).toMonoidHom
  let m₀ : Δ →* K := m
  let b : Δ →* A := β₀.comp u₀
  have hf : (K).subtype.comp m₀ = b :=
    MonoidHom.ext (geometricProPMetabelianKernelEquiv_apply_mk k κ X (i ≫ c) ξY p)
  have hAbs : G = J.map S := genericPlaceInertia_eq_absoluteInertiaImage Y s.val (Q s)
  have hI : family s = G.map m₀ :=
    Subgroup.map_map G (e).toMonoidHom (proPMetabelianMk p Δ).toMonoidHom
  have h := cuspAbsoluteImage_of_factorizations S m₀ (K).subtype b J G (family s) hAbs hI hf
  have hb : b.comp S = b₀ := MonoidHom.comp_assoc S u₀ β₀
  have hs : (arithmeticCuspMark K family s).val = (family s).map (K).subtype := rfl
  exact hs.trans (h.trans (congrArg J.map hb))

include hj hfield hproj hbase hMiso in
/-- Arithmetic conjugation preserves the actual retained cusp lifts,
by the intrinsic criterion of Proposition 5.4. -/
theorem metabelian_marked_cuspLifts_conj
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm) :
    let J := fun s : M.openBoundaryPlaces j => (I s).toSubgroup.map (K).subtype
    ∀ (a : A) (L : Subgroup A), L ∈ arithmeticCuspLifts K J →
      L.map (MulAut.conj a).toMonoidHom ∈ arithmeticCuspLifts K J := by
  intro J a L hL
  have R := metabelian_marked_cuspLift_iff_recognized k κ c i M Miso hMiso j hj hfield
    hproj hbase Q p hthree hconst hactual halign
  exact (R _).mpr (isRecognizedCuspLift_conj p r hP ((R L).mp hL) a)

end AnabelianGeometry.WeightFiltration
