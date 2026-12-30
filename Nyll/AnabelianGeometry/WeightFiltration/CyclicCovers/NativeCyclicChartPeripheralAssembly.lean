module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicRawPeripheralConsumer

/-! # Assembling the chart decomposition and inertia witnesses -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.KummerTheory
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

attribute [local instance] compactRawCyclicPeripheralKernel

universe u v

variable
    (L κ : Type) [Field L] [CharZero L] [Field.FG L]
    [Field κ] [CharZero κ] [Algebra L κ] [IsAlgClosed κ] [IsAlgClosure L κ]
    (S T : Finset (Projectivization L (L × L))) (τY : S ≃ T)
    (τB : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart L κ S) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart L κ T))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme L κ S).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme L κ T).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme L κ S).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme L κ T).functionField Ω₂]
    (p : ℕ) [Fact p.Prime]
    {P V : Type u} {Q W : Type v}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [CompactSpace W] [T2Space W]
    (π₁ : P →ₜ* Gal(κ/L)) (π₂ : Q →ₜ* Gal(κ/L))
    (Φ : ArithmeticProPMetabelianQuotient p π₁ ≃ₜ* ArithmeticProPMetabelianQuotient p π₂)
    (i₁ : V →* P) (i₂ : W →* Q)
    (fRaw : V →* rationalConfigurationArithmeticGroup L κ S Ω₁)
    (gRaw : W →* rationalConfigurationArithmeticGroup L κ T Ω₂)
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p])


variable
    (qV : V →ₜ* Gal(κ/L)) (qW : W →ₜ* Gal(κ/L))
    (f : OverQuotientEquiv
      (arithmeticFirstProjection (arithmeticProPProjection p qV)).toMonoidHom
      (rationalConfigurationArithmeticProPAbelianProjection L κ S Ω₁ p).toMonoidHom)
    (g : OverQuotientEquiv
      (arithmeticFirstProjection (arithmeticProPProjection p qW)).toMonoidHom
      (rationalConfigurationArithmeticProPAbelianProjection L κ T Ω₂ p).toMonoidHom)
    (hf : ∀ x, f.val (arithmeticProPFirstMk p qV x) =
      rationalConfigurationArithmeticProPAbelianMk L κ S Ω₁ p (fRaw x))
    (hg : ∀ x, g.val (arithmeticProPFirstMk p qW x) =
      rationalConfigurationArithmeticProPAbelianMk L κ T Ω₂ p (gRaw x))
    (hraw : NativeCyclicRawPeripheralData L κ S T τY τB Ω₁ Ω₂ p π₁ π₂ Φ i₁ i₂ fRaw gRaw e u)

include hf hg hraw in
/-- Pass both exact raw comparisons to the arithmetic first quotients of
the same pointed covers. -/
theorem nativeCyclicChartPeripheral_of_raw :
    NativeCyclicChartPeripheralData L κ S T τY τB Ω₁ Ω₂ p π₁ π₂ Φ qV qW i₁ i₂ f g e u := by
  let decomp := nativeCyclicChartPeripheral_decomposition_of_raw L κ S T τY τB Ω₁ Ω₂ p π₁ π₂ Φ
    i₁ i₂ fRaw gRaw e u qV qW f g hf hg hraw
  let inertia := nativeCyclicChartPeripheral_inertia_of_raw L κ S T τY τB Ω₁ Ω₂ p π₁ π₂ Φ
    i₁ i₂ fRaw gRaw e u qV qW f g hf hg hraw
  constructor
  · unfold NativeCyclicChartDecompositionData
    with_reducible exact decomp
  · unfold NativeCyclicChartInertiaData
    with_reducible exact inertia

end AnabelianGeometry.WeightFiltration
