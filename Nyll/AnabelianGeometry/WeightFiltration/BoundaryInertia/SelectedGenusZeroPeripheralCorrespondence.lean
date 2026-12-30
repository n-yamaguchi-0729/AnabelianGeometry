module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GenusZeroPeripheralModel
public import Nyll.AlgebraicCurves.Models.Ramification.BoundaryNormalizationPrimes

/-! # The original peripheral correspondence for a specified marked isomorphism -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace SchemeTheory
open AnabelianGeometry.ArithmeticIsomorphisms
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  markedCuspSourceSMulRatFunc markedCuspSourceCurve

variable {k : Type} [Field k] [CharZero k]
variable {X Y : GenusZeroHyperbolicCurve k}
  {Λ₁ Λ₂ Ω₁ Ω₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
  [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra X.toScheme.functionField Ω₁] [Algebra Y.toScheme.functionField Ω₂]
  {x : Spec (.of Λ₁) ⟶ X.toScheme} {y : Spec (.of Λ₂) ⟶ Y.toScheme}
  (P : GenusZeroPeripheralModel X x Ω₁) (Q : GenusZeroPeripheralModel Y y Ω₂)

/-- Choose a maximal ideal at every original geometric boundary valuation,
using the ambient algebra induced by this chart's function-field equivalence. -/
def GenusZeroPeripheralModel.boundaryPrimeFamily :
    let κ := AlgebraicClosure k
    let M := projectiveLineRatFuncModel κ
    let : IsOpenImmersion P.chart := P.isOpen
    let : Algebra X.geometricScheme.functionField Ω₁ := P.functionAlgebra
    let e := M.ffEquiv.trans P.chart.functionFieldRingEquivOfIsOpenImmersion
    let : Algebra (RatFunc κ) Ω₁ := ((algebraMap X.geometricScheme.functionField Ω₁).comp
      e.toRingHom).toAlgebra
    let : ∀ v : M.openBoundaryPlaces P.chart, Algebra v.val.toValuationSubring Ω₁ :=
      fun v => ((algebraMap (RatFunc κ) Ω₁).comp
        (algebraMap v.val.toValuationSubring (RatFunc κ))).toAlgebra
    { J : ∀ v : M.openBoundaryPlaces P.chart,
        Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω₁) //
      ∀ v, (J v).IsMaximal } := by
  intro κ M hOpen aGeom e aRat aVal
  exact ⟨M.boundaryNormalizationPrimes (Ω := Ω₁) P.chart,
    M.boundaryNormalizationPrimes_isMaximal (Ω := Ω₁) P.chart⟩

variable (ell : ℕ) [Fact ell.Prime]
  (Φ : OverQuotientEquiv (X.metabelianMarking P.arithmeticPoint ell).toMonoidHom
    (Y.metabelianMarking Q.arithmeticPoint ell).toMonoidHom)

/-- The original peripheral conclusion for the specified aligned isomorphism
and the chosen maximal normalization primes on both curves. -/
def GenusZeroPeripheralModel.selectedCorrespondence : Prop := by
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
  exact OriginalModelMarkedPeripheralOutput k κ X.compactificationToBase X.openCurve.ι
    M P.properIso P.properBase P.chart P.chartProjection P.chartBase Ω₁
    Y.compactificationToBase Y.openCurve.ι M Q.properIso Q.properBase
    Q.chart Q.chartProjection Q.chartBase Ω₂ ell
    P.boundaryPrimeFamily.val P.boundaryPrimeFamily.property
    Q.boundaryPrimeFamily.val Q.boundaryPrimeFamily.property
    P.geometricCoefficient P.arithmeticCoefficient P.arithmeticAlignment
    Q.geometricCoefficient Q.arithmeticCoefficient Q.arithmeticAlignment Φ.val Φ.property

/-- Specializing the correspondence supplies the boundary permutation, the
common unit, Galois equivariance, and the actual local inertia/decomposition
comparisons for this marked isomorphism. -/
theorem GenusZeroPeripheralModel.correspondence_at (h : P.correspondence Q ell) :
    P.selectedCorrespondence Q ell Φ := by
  unfold GenusZeroPeripheralModel.correspondence at h
  have hselected := h P.boundaryPrimeFamily.val P.boundaryPrimeFamily.property
    Q.boundaryPrimeFamily.val Q.boundaryPrimeFamily.property
    P.geometricCoefficient P.arithmeticCoefficient P.arithmeticAlignment
    Q.geometricCoefficient Q.arithmeticCoefficient Q.arithmeticAlignment Φ.val Φ.property
  unfold GenusZeroPeripheralModel.selectedCorrespondence
  with_reducible exact hselected

end AnabelianGeometry.WeightFiltration
