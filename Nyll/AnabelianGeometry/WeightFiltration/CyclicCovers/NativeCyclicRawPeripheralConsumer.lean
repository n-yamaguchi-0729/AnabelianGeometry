module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicChartMarking

/-! # The first quotient of the actual raw peripheral comparison -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.KummerTheory
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactRawCyclicPeripheralKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

section SingleChart

variable
    (L κ : Type) [Field L] [CharZero L] [Field.FG L]
    [Field κ] [CharZero κ] [Algebra L κ] [IsAlgClosed κ] [IsAlgClosure L κ]
    (S : Finset (Projectivization L (L × L)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme L κ S).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme L κ S).functionField Ω]
    (p : ℕ) [Fact p.Prime]
    {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    (q : V →ₜ* Gal(κ/L)) (r : V →* rationalConfigurationArithmeticGroup L κ S Ω)
    (f : OverQuotientEquiv
      (arithmeticFirstProjection (arithmeticProPProjection p q)).toMonoidHom
      (rationalConfigurationArithmeticProPAbelianProjection L κ S Ω p).toMonoidHom)

/-- One actual decomposition image through the native first comparison. -/
theorem rationalConfiguration_chartFirst_decomposition_of_raw
    (hf : ∀ x, f.val (arithmeticProPFirstMk p q x) =
      rationalConfigurationArithmeticProPAbelianMk L κ S Ω p (r x))
    (a : S) (A : Subgroup V) (c : rationalConfigurationArithmeticGroup L κ S Ω)
    (hA : A.map r =
      (rationalConfigurationChosenDecomposition L κ S Ω
        (rationalConfigurationBoundaryPlace L κ S a)).map (MulAut.conj c).toMonoidHom) :
    (A.map (arithmeticProPFirstMk p q).toMonoidHom).map f.val.toMonoidHom =
      (rationalConfigurationProPAbelianDecomposition L κ S Ω p a).map
        (MulAut.conj (rationalConfigurationArithmeticProPAbelianMk L κ S Ω p c)).toMonoidHom :=
  nativeCyclicChart_decompositionImage (arithmeticProPFirstMk p q).toMonoidHom
    (rationalConfigurationArithmeticProPAbelianMk L κ S Ω p).toMonoidHom f.val.toMonoidHom
    r hf A _ c hA

omit [Field.FG L] [CharZero κ] [IsAlgClosed κ]
  [IsAlgClosure (originalFieldGeometricScheme L κ S).functionField Ω] in
/-- One actual inertia representative in the native first comparison. -/
theorem rationalConfiguration_chartFirst_inertia_of_raw
    (hf : ∀ x, f.val (arithmeticProPFirstMk p q x) =
      rationalConfigurationArithmeticProPAbelianMk L κ S Ω p (r x))
    (x : V) (v : rationalConfigurationGeometricGroup L κ S Ω)
    (a : TopologicalAbelianization (rationalConfigurationProPGroup L κ S Ω p))
    (hx : r x = rationalConfigurationGeometricInclusion L κ S Ω v)
    (hv : TopologicalAbelianization.mk _ (rationalConfigurationProPProjection L κ S Ω p v) = a) :
    f.val (arithmeticProPFirstMk p q x) =
      (rationalConfigurationArithmeticProPAbelianKernelEquiv L κ S Ω p a).val := by
  let m := rationalConfigurationArithmeticProPAbelianMk L κ S Ω p
  exact (hf x).trans ((congrArg m hx).trans
    (rationalConfiguration_firstMk_eq_of_primaryRepresentative L κ S Ω p v a hv))

end SingleChart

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
    {P Q V W : Type*}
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

/-- The decomposition witnesses before passage to the arithmetic first quotient. -/
abbrev NativeCyclicRawDecomposition : Prop :=
  ∀ a : S, ∃ (D₁ : Subgroup P) (D₂ : Subgroup Q)
      (A₁ : Subgroup V) (A₂ : Subgroup W)
      (c₁ : rationalConfigurationArithmeticGroup L κ S Ω₁)
      (c₂ : rationalConfigurationArithmeticGroup L κ T Ω₂),
    (D₁.map (arithmeticProPMetabelianMk p π₁).toMonoidHom).map Φ.toMonoidHom =
      D₂.map (arithmeticProPMetabelianMk p π₂).toMonoidHom ∧
    A₁.map i₁ = D₁ ⊓ i₁.range ∧ A₂.map i₂ = D₂ ⊓ i₂.range ∧
    A₁.map fRaw =
      (rationalConfigurationChosenDecomposition L κ S Ω₁
        (rationalConfigurationBoundaryPlace L κ S a)).map (MulAut.conj c₁).toMonoidHom ∧
    A₂.map gRaw =
      (rationalConfigurationChosenDecomposition L κ T Ω₂
        (rationalConfigurationBoundaryPlace L κ T (τY a))).map (MulAut.conj c₂).toMonoidHom

/-- The inertia representatives before passage to the arithmetic first quotient. -/
abbrev NativeCyclicRawInertia : Prop :=
  ∀ a z, ∃ (x : V) (y : W)
      (v₁ : rationalConfigurationGeometricGroup L κ S Ω₁)
      (v₂ : rationalConfigurationGeometricGroup L κ T Ω₂),
    Φ (arithmeticProPMetabelianMk p π₁ (i₁ x)) =
      arithmeticProPMetabelianMk p π₂ (i₂ y) ∧
    fRaw x = rationalConfigurationGeometricInclusion L κ S Ω₁ v₁ ∧
    gRaw y = rationalConfigurationGeometricInclusion L κ T Ω₂ v₂ ∧
    TopologicalAbelianization.mk _ (rationalConfigurationProPProjection L κ S Ω₁ p v₁) =
      rationalConfigurationPrimaryBoundaryHom L κ S Ω₁ p a (e (Multiplicative.ofAdd z)) ∧
    TopologicalAbelianization.mk _ (rationalConfigurationProPProjection L κ T Ω₂ p v₂) =
      rationalConfigurationPrimaryBoundaryHom L κ T Ω₂ p (τB a) (e (Multiplicative.ofAdd (u * z)))

/-- The exact raw subgroups and representatives before passage through
the marked arithmetic first quotient of the two actual chart points. -/
structure NativeCyclicRawPeripheralData : Prop where
  /-- The same prime gives its ambient intersection and its chart image. -/
  decomposition : NativeCyclicRawDecomposition L κ S T τY Ω₁ Ω₂ p π₁ π₂ Φ i₁ i₂ fRaw gRaw
  /-- The same original retained representatives yield the chart inertia parameters. -/
  inertia : NativeCyclicRawInertia L κ S T τB Ω₁ Ω₂ p π₁ π₂ Φ i₁ i₂ fRaw gRaw e u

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
/-- The actual raw subgroups give the first-quotient decomposition
comparison used in the marking. -/
theorem nativeCyclicChartPeripheral_decomposition_of_raw (a : S) :
    ∃ (D₁ : Subgroup P) (D₂ : Subgroup Q) (A₁ : Subgroup V) (A₂ : Subgroup W)
      (c₁ : rationalConfigurationArithmeticProPAbelianGroup L κ S Ω₁ p)
      (c₂ : rationalConfigurationArithmeticProPAbelianGroup L κ T Ω₂ p),
    (D₁.map (arithmeticProPMetabelianMk p π₁).toMonoidHom).map Φ.toMonoidHom =
      D₂.map (arithmeticProPMetabelianMk p π₂).toMonoidHom ∧
    A₁.map i₁ = D₁ ⊓ i₁.range ∧ A₂.map i₂ = D₂ ⊓ i₂.range ∧
    ((A₁.map (arithmeticProPFirstMk p qV).toMonoidHom).map f.val.toMonoidHom) =
      (rationalConfigurationProPAbelianDecomposition L κ S Ω₁ p a).map
        (MulAut.conj c₁).toMonoidHom ∧
    ((A₂.map (arithmeticProPFirstMk p qW).toMonoidHom).map g.val.toMonoidHom) =
      (rationalConfigurationProPAbelianDecomposition L κ T Ω₂ p (τY a)).map
        (MulAut.conj c₂).toMonoidHom := by
  obtain ⟨D₁, D₂, A₁, A₂, c₁, c₂, hD, hI₁, hI₂, hA₁, hA₂⟩ := hraw.decomposition a
  let m₁ := rationalConfigurationArithmeticProPAbelianMk L κ S Ω₁ p
  let m₂ := rationalConfigurationArithmeticProPAbelianMk L κ T Ω₂ p
  have h₁ := rationalConfiguration_chartFirst_decomposition_of_raw
    L κ S Ω₁ p qV fRaw f hf a A₁ c₁ hA₁
  have h₂ := rationalConfiguration_chartFirst_decomposition_of_raw
    L κ T Ω₂ p qW gRaw g hg (τY a) A₂ c₂ hA₂
  exact ⟨D₁, D₂, A₁, A₂, m₁ c₁, m₂ c₂, hD, hI₁, hI₂, h₁, h₂⟩

include hf hg hraw in
/-- The actual raw representatives give the first-quotient primary
parameters used in the marking. -/
theorem nativeCyclicChartPeripheral_inertia_of_raw
    (a : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart L κ S)) (z : ℤ_[p]) :
    ∃ (x : V) (y : W),
    Φ (arithmeticProPMetabelianMk p π₁ (i₁ x)) =
      arithmeticProPMetabelianMk p π₂ (i₂ y) ∧
    f.val (arithmeticProPFirstMk p qV x) =
      (rationalConfigurationArithmeticProPAbelianKernelEquiv L κ S Ω₁ p
        (rationalConfigurationPrimaryBoundaryHom L κ S Ω₁ p a (e (Multiplicative.ofAdd z)))).val ∧
    g.val (arithmeticProPFirstMk p qW y) =
      (rationalConfigurationArithmeticProPAbelianKernelEquiv L κ T Ω₂ p
        (rationalConfigurationPrimaryBoundaryHom L κ T Ω₂ p (τB a)
          (e (Multiplicative.ofAdd (u * z))))).val := by
  obtain ⟨x, y, v₁, v₂, hxy, hx, hy, hv₁, hv₂⟩ := hraw.inertia a z
  refine ⟨x, y, hxy, ?_, ?_⟩
  · exact rationalConfiguration_chartFirst_inertia_of_raw L κ S Ω₁ p qV fRaw f hf x v₁ _ hx hv₁
  · exact rationalConfiguration_chartFirst_inertia_of_raw L κ T Ω₂ p qW gRaw g hg y v₂ _ hy hv₂

end AnabelianGeometry.WeightFiltration
