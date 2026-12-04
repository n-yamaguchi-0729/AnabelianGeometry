module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenusZeroHyperbolicCurve
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedMetabelianCuspData
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalModelMarkedPeripheralCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.RationalOriginalChartGeometry

/-! # Original peripheral models at arbitrary geometric points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  markedCuspSourceSMulRatFunc markedCuspSourceCurve

variable {k : Type} [Field k] [CharZero k]

local instance compactPeripheralModelArithmeticKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (r : P →ₜ* Γ) :
    CompactSpace r.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker r).isClosedEmbedding_subtypeVal.compactSpace

/-- The geometric curve is the original base change. -/
abbrev GenusZeroHyperbolicCurve.geometricScheme (X : GenusZeroHyperbolicCurve k) : Scheme :=
  pullback (specMap k (AlgebraicClosure k)) X.toBase

instance (X : GenusZeroHyperbolicCurve k) : IsIntegral X.geometricScheme :=
  IsIntegral.of_isIso (pullbackSymmetry X.toBase (specMap k (AlgebraicClosure k))).hom

/-- An original geometric chart, its ambient field, and the arithmetic
fiber comparison to the specified original point. -/
structure GenusZeroPeripheralModel
    (X : GenusZeroHyperbolicCurve k) {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Λ) ⟶ X.toScheme)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [IsSepClosed Ω]
    [Algebra X.toScheme.functionField Ω] where
  /-- The projective chart of the original compactification. -/
  properIso : (projectiveLineRatFuncModel (AlgebraicClosure k)).C ≅
    pullback X.compactificationToBase (specMap k (AlgebraicClosure k))
  /-- Compatibility of the projective chart with the coefficients. -/
  properBase : properIso.hom ≫ pullback.snd X.compactificationToBase
      (specMap k (AlgebraicClosure k)) = (projectiveLineRatFuncModel (AlgebraicClosure k)).toBase
  /-- The open chart into the same projective line. -/
  chart : X.geometricScheme ⟶ (projectiveLineRatFuncModel (AlgebraicClosure k)).C
  /-- The chart is an open immersion. -/
  [isOpen : IsOpenImmersion chart]
  /-- The original geometric open is compact. -/
  [isCompact : CompactSpace X.geometricScheme]
  /-- The chart commutes with the original open immersion. -/
  chartProjection : chart ≫ properIso.hom ≫ pullback.fst X.compactificationToBase
      (specMap k (AlgebraicClosure k)) =
    pullback.snd (specMap k (AlgebraicClosure k)) X.toBase ≫ X.openCurve.ι
  /-- The chart carries the original coefficient projection. -/
  chartBase : chart ≫ (projectiveLineRatFuncModel (AlgebraicClosure k)).toBase =
    pullback.fst (specMap k (AlgebraicClosure k)) X.toBase
  /-- The original function field embedded in the ambient algebraic closure. -/
  [functionAlgebra : Algebra X.geometricScheme.functionField Ω]
  /-- The ambient field is an algebraic closure of that field. -/
  [functionClosure : IsAlgClosure X.geometricScheme.functionField Ω]
  /-- The original absolute coefficient field embedded in the ambient field. -/
  [coefficientAlgebra : Algebra (AlgebraicClosure k) Ω]
  /-- The base coefficients embedded in the ambient field. -/
  [baseAlgebra : Algebra k Ω]
  /-- The base and geometric coefficient embeddings commute. -/
  [coefficientTower : IsScalarTower k (AlgebraicClosure k) Ω]
  /-- The geometric point has the specified coefficient projection. -/
  geometricCoefficient : X.geometricScheme.genericExtensionMorphism Ω ≫
      pullback.fst (specMap k (AlgebraicClosure k)) X.toBase = ξ (AlgebraicClosure k) Ω
  /-- The arithmetic projection is the original generic point. -/
  arithmeticGenericPoint : X.geometricScheme.genericExtensionMorphism Ω ≫
      pullback.snd (specMap k (AlgebraicClosure k)) X.toBase =
    X.toScheme.genericExtensionMorphism Ω
  /-- The arithmetic point has the specified base projection. -/
  arithmeticCoefficient : (X.geometricScheme.genericExtensionMorphism Ω ≫
      pullback.snd (specMap k (AlgebraicClosure k)) X.toBase) ≫ X.toBase = ξ k Ω
  /-- The coefficient embedding realizes the chosen arithmetic marking. -/
  arithmeticAlignment : fieldFiberExtensionIso k (AlgebraicClosure k) Ω ≪≫
      (eqToIso (congrArg fiber arithmeticCoefficient)).symm =
    ((nonempty_fiber_iso ((X.geometricScheme.genericExtensionMorphism Ω ≫
      pullback.snd (specMap k (AlgebraicClosure k)) X.toBase) ≫ X.toBase)
      (ξ k (AlgebraicClosure k))).some).symm
  /-- The comparison with the user's original geometric point. -/
  pointPath : fiber x ≅ fiber (X.geometricScheme.genericExtensionMorphism Ω ≫
    pullback.snd (specMap k (AlgebraicClosure k)) X.toBase)
  /-- The point comparison preserves the specified arithmetic marking. -/
  pointPath_marked :
    ∀ z, arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase
      (X.geometricScheme.genericExtensionMorphism Ω ≫
        pullback.snd (specMap k (AlgebraicClosure k)) X.toBase) (continuousConjAut pointPath z) =
      arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase x z

/-- The arithmetic projection of the aligned original geometric point. -/
def GenusZeroPeripheralModel.arithmeticPoint
    {X : GenusZeroHyperbolicCurve k} {Λ Ω : Type} [Field Λ] [IsSepClosed Λ]
    [Field Ω] [IsAlgClosed Ω] [IsSepClosed Ω] [Algebra X.toScheme.functionField Ω]
    {x : Spec (.of Λ) ⟶ X.toScheme} (P : GenusZeroPeripheralModel X x Ω) :
    Spec (.of Ω) ⟶ X.toScheme :=
  let _ : Algebra X.geometricScheme.functionField Ω := P.functionAlgebra
  X.geometricScheme.genericExtensionMorphism Ω ≫
    pullback.snd (specMap k (AlgebraicClosure k)) X.toBase

/-- The chosen point path induces the same marking over the original
absolute Galois group after both geometric quotients. -/
def GenusZeroPeripheralModel.markedPointChange
    {X : GenusZeroHyperbolicCurve k} {Λ Ω : Type} [Field Λ] [IsSepClosed Λ]
    [Field Ω] [IsAlgClosed Ω] [IsSepClosed Ω] [Algebra X.toScheme.functionField Ω]
    {x : Spec (.of Λ) ⟶ X.toScheme} (P : GenusZeroPeripheralModel X x Ω)
    (ell : ℕ) [Fact ell.Prime] :
    OverQuotientEquiv (X.metabelianMarking x ell).toMonoidHom
      (X.metabelianMarking P.arithmeticPoint ell).toMonoidHom := by
  let p := arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase x
  let q := arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase P.arithmeticPoint
  let t : OverQuotientEquiv p.toMonoidHom q.toMonoidHom :=
    ⟨continuousConjAut P.pointPath, P.pointPath_marked⟩
  exact t.proPMetabelian ell p q

/-- The original peripheral correspondence for the chosen charts, including
its actual Galois action, original arithmetic decompositions and common unit. -/
def GenusZeroPeripheralModel.correspondence
    {X Y : GenusZeroHyperbolicCurve k}
    {Λ₁ Λ₂ Ω₁ Ω₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra X.toScheme.functionField Ω₁] [Algebra Y.toScheme.functionField Ω₂]
    {x : Spec (.of Λ₁) ⟶ X.toScheme} {y : Spec (.of Λ₂) ⟶ Y.toScheme}
    (P : GenusZeroPeripheralModel X x Ω₁) (Q : GenusZeroPeripheralModel Y y Ω₂)
    (ell : ℕ) [Fact ell.Prime] : Prop := by
  let κ := AlgebraicClosure k
  let M := projectiveLineRatFuncModel κ
  let : Algebra k Ω₁ := P.baseAlgebra
  let : Algebra k Ω₂ := Q.baseAlgebra
  let : Algebra κ Ω₁ := P.coefficientAlgebra
  let : Algebra κ Ω₂ := Q.coefficientAlgebra
  let : IsScalarTower k κ Ω₁ := P.coefficientTower
  let : IsScalarTower k κ Ω₂ := Q.coefficientTower
  let : CompactSpace X.geometricScheme := P.isCompact
  let : CompactSpace Y.geometricScheme := Q.isCompact
  let : IsOpenImmersion P.chart := P.isOpen
  let : IsOpenImmersion Q.chart := Q.isOpen
  let : Algebra X.geometricScheme.functionField Ω₁ := P.functionAlgebra
  let : Algebra Y.geometricScheme.functionField Ω₂ := Q.functionAlgebra
  let : IsAlgClosure X.geometricScheme.functionField Ω₁ := P.functionClosure
  let : IsAlgClosure Y.geometricScheme.functionField Ω₂ := Q.functionClosure
  let h₁ :=
    @rationalOriginalChart_geometry κ _ X.geometricScheme _ P.isCompact P.chart P.isOpen
  let h₂ :=
    @rationalOriginalChart_geometry κ _ Y.geometricScheme _ Q.isCompact Q.chart Q.isOpen
  let : IsNormalIntegral X.geometricScheme := h₁.1
  let : IsNormalIntegral Y.geometricScheme := h₂.1
  let : IsLocallyNoetherian X.geometricScheme := h₁.2.1
  let : IsLocallyNoetherian Y.geometricScheme := h₂.2.1
  let : QuasiCompact P.chart := h₁.2.2.1
  let : QuasiCompact Q.chart := h₂.2.2.1
  let : QuasiSeparated P.chart := h₁.2.2.2
  let : QuasiSeparated Q.chart := h₂.2.2.2
  exact OriginalModelMarkedPeripheralAllOutput k κ X.compactificationToBase X.openCurve.ι
    M P.properIso P.properBase P.chart P.chartProjection P.chartBase Ω₁
    Y.compactificationToBase Y.openCurve.ι M Q.properIso Q.properBase
    Q.chart Q.chartProjection Q.chartBase Ω₂ ell

end AnabelianGeometry.WeightFiltration
