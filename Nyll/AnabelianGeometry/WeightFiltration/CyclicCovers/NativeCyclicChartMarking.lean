module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.CyclicCoverNativeFirstComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFirstChartTransport
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicKummerRecovery

/-! # Marking the literal cover charts from the original pointed cover comparisons -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.KummerTheory
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

universe u v

local instance compactNativeChartMarkingKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The raw chart intersection gives its exact first-quotient image under
the same pointed comparison, including the projected conjugator. -/
theorem nativeCyclicChart_decompositionImage
    {V X A B : Type*} [Group V] [Group X] [Group A] [Group B]
    (nativeMk : V →* A) (chartMk : X →* B) (firstComparison : A →* B)
    (rawComparison : V →* X)
    (hrep : ∀ x, firstComparison (nativeMk x) = chartMk (rawComparison x))
    (D : Subgroup V) (E : Subgroup X) (c : X)
    (hD : D.map rawComparison = E.map (MulAut.conj c).toMonoidHom) :
    (D.map nativeMk).map firstComparison = (E.map chartMk).map
      (MulAut.conj (chartMk c)).toMonoidHom := by
  have hcmp : firstComparison.comp nativeMk = chartMk.comp rawComparison := MonoidHom.ext hrep
  have hc : chartMk.comp (MulAut.conj c).toMonoidHom =
      (MulAut.conj (chartMk c)).toMonoidHom.comp chartMk := by
    apply MonoidHom.ext
    intro x
    change chartMk (c * x * c⁻¹) = chartMk c * chartMk x * (chartMk c)⁻¹
    rw [map_mul, map_mul, map_inv]
  rw [Subgroup.map_map, hcmp, ← Subgroup.map_map, hD, Subgroup.map_map, hc, ← Subgroup.map_map]

/-- Evaluating an actual geometric representative in the arithmetic first
quotient gives the chart primary parameter it represents. -/
theorem rationalConfiguration_firstMk_eq_of_primaryRepresentative
    (L κ : Type) [Field L] [CharZero L] [Field κ] [Algebra L κ] [IsAlgClosure L κ]
    (S : Finset (Projectivization L (L × L)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme L κ S).functionField Ω]
    (p : ℕ) [Fact p.Prime]
    (x : rationalConfigurationGeometricGroup L κ S Ω)
    (b : TopologicalAbelianization (rationalConfigurationProPGroup L κ S Ω p))
    (hb : TopologicalAbelianization.mk _ (rationalConfigurationProPProjection L κ S Ω p x) = b) :
    rationalConfigurationArithmeticProPAbelianMk L κ S Ω p
        (rationalConfigurationGeometricInclusion L κ S Ω x) =
      (rationalConfigurationArithmeticProPAbelianKernelEquiv L κ S Ω p b).val :=
  (rationalConfigurationArithmeticProPAbelianKernelEquiv_mk L κ S Ω p x).symm.trans
    (congrArg (fun z => (rationalConfigurationArithmeticProPAbelianKernelEquiv L κ S Ω p z).val) hb)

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
    (qV : V →ₜ* Gal(κ/L)) (qW : W →ₜ* Gal(κ/L))
    (i₁ : V →* P) (i₂ : W →* Q)

variable
    (f : OverQuotientEquiv
      (arithmeticFirstProjection (arithmeticProPProjection p qV)).toMonoidHom
      (rationalConfigurationArithmeticProPAbelianProjection L κ S Ω₁ p).toMonoidHom)
    (g : OverQuotientEquiv
      (arithmeticFirstProjection (arithmeticProPProjection p qW)).toMonoidHom
      (rationalConfigurationArithmeticProPAbelianProjection L κ T Ω₂ p).toMonoidHom)
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p])

/-- The exact decomposition intersections and chart images at a fixed
projective cusp matching. -/
def NativeCyclicChartDecompositionData : Prop :=
  ∀ a : S, ∃ (D₁ : Subgroup P) (D₂ : Subgroup Q)
      (A₁ : Subgroup V) (A₂ : Subgroup W)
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
        (MulAut.conj c₂).toMonoidHom

/-- The two chart parameters represented by the matched original elements
at the same boundary-place correspondence. -/
def NativeCyclicChartInertiaData : Prop :=
  ∀ a z, ∃ (x : V) (y : W),
    Φ (arithmeticProPMetabelianMk p π₁ (i₁ x)) =
      arithmeticProPMetabelianMk p π₂ (i₂ y) ∧
    f.val (arithmeticProPFirstMk p qV x) =
      (rationalConfigurationArithmeticProPAbelianKernelEquiv L κ S Ω₁ p
        (rationalConfigurationPrimaryBoundaryHom L κ S Ω₁ p a (e (Multiplicative.ofAdd z)))).val ∧
    g.val (arithmeticProPFirstMk p qW y) =
      (rationalConfigurationArithmeticProPAbelianKernelEquiv L κ T Ω₂ p
        (rationalConfigurationPrimaryBoundaryHom L κ T Ω₂ p (τB a)
          (e (Multiplicative.ofAdd (u * z))))).val

/-- The local inputs retain the exact original intersections and the original
retained representatives of the matched normalization primes. They refer to
one fixed projective cusp correspondence and its boundary-place counterpart. -/
structure NativeCyclicChartPeripheralData : Prop where
  /-- The decomposition intersections for each matched cusp and their chart images. -/
  decomposition : NativeCyclicChartDecompositionData L κ S T τY Ω₁ Ω₂ p π₁ π₂ Φ qV qW i₁ i₂ f g
  /-- The two chart parameters are represented by the matched original elements. -/
  inertia : NativeCyclicChartInertiaData L κ S T τB Ω₁ Ω₂ p π₁ π₂ Φ qV qW i₁ i₂ f g e u

/-- The pointings and chart identifications transport the exact native first
comparison to the literal charts. The same marked comparison supplies the
primary scalar and both decomposition images used by Kummer recovery. -/
theorem exists_cyclicFirstBoundaryMarking_of_nativeComparison
    (comparison : CyclicCoverFirstComparison p π₁ π₂ Φ qV qW i₁ i₂)
    (peripheral :
      NativeCyclicChartPeripheralData L κ S T τY τB Ω₁ Ω₂ p π₁ π₂ Φ qV qW i₁ i₂ f g e u) :
    ∃ (β : rationalConfigurationArithmeticProPAbelianGroup L κ S Ω₁ p ≃ₜ*
          rationalConfigurationArithmeticProPAbelianGroup L κ T Ω₂ p)
      (hβ : ∀ x, rationalConfigurationArithmeticProPAbelianProjection L κ T Ω₂ p (β x) =
        rationalConfigurationArithmeticProPAbelianProjection L κ S Ω₁ p x),
      CyclicFirstBoundaryMarking L κ S T τY τB Ω₁ Ω₂ p β hβ e u := by
  unfold CyclicCoverFirstComparison at comparison
  obtain ⟨β, hβ, hrep, hgroup⟩ := comparison
  let β₀ : OverQuotientEquiv
      (arithmeticFirstProjection (arithmeticProPProjection p qV)).toMonoidHom
      (arithmeticFirstProjection (arithmeticProPProjection p qW)).toMonoidHom := ⟨β, hβ⟩
  let B := (f.symm.trans β₀).trans g
  refine ⟨B.val, B.property, ?_⟩
  unfold CyclicFirstBoundaryMarking
  constructor
  · unfold SplitPrimaryBoundaryMultiplier
    intro a z
    have h := peripheral.inertia
    unfold NativeCyclicChartInertiaData at h
    obtain ⟨x, y, hxy, hx, hy⟩ := h a z
    let E₁ := rationalConfigurationArithmeticProPAbelianKernelEquiv L κ S Ω₁ p
    let E₂ := rationalConfigurationArithmeticProPAbelianKernelEquiv L κ T Ω₂ p
    let b₁ := rationalConfigurationPrimaryBoundaryHom L κ S Ω₁ p a (e (Multiplicative.ofAdd z))
    let b₂ := rationalConfigurationPrimaryBoundaryHom L κ T Ω₂ p (τB a)
      (e (Multiplicative.ofAdd (u * z)))
    apply E₂.injective
    change E₂ (E₂.symm
      (kernelContinuousMulEquiv B.val _ _ B.property (E₁ b₁))) = E₂ b₂
    rw [E₂.apply_symm_apply]
    apply Subtype.ext
    change B.val (E₁ b₁).val = (E₂ b₂).val
    have hB : B.val (f.val (arithmeticProPFirstMk p qV x)) =
        g.val (β (arithmeticProPFirstMk p qV x)) := by
      change g.val (β (f.val.symm (f.val (arithmeticProPFirstMk p qV x)))) = _
      rw [f.val.symm_apply_apply]
    exact (congrArg B.val hx.symm).trans
      (hB.trans ((congrArg g.val (hrep x y hxy)).trans hy))
  · intro a
    have h := peripheral.decomposition
    unfold NativeCyclicChartDecompositionData at h
    obtain ⟨D₁, D₂, A₁, A₂, c₁, c₂, hD, hA₁, hA₂, hB₁, hB₂⟩ := h a
    let G₁ := A₁.map (arithmeticProPFirstMk p qV).toMonoidHom
    let G₂ := A₂.map (arithmeticProPFirstMk p qW).toMonoidHom
    let Q₀ := ArithmeticFirstQuotient (arithmeticProPProjection p qW).toMonoidHom.ker
    have hOne : (MulAut.conj (1 : Q₀)).toMonoidHom = MonoidHom.id Q₀ := by
      apply MonoidHom.ext
      intro x
      change (1 : Q₀) * x * (1 : Q₀)⁻¹ = x
      rw [one_mul, inv_one, mul_one]
    have hNative : G₁.map β₀.val.toMonoidHom = G₂.map (MulAut.conj 1).toMonoidHom := by
      rw [hOne, Subgroup.map_id]
      exact hgroup D₁ D₂ A₁ A₂ hD hA₁ hA₂
    exact ⟨_, OverQuotientEquiv.transport_cusp_conjugacy f g β₀
      G₁ G₂ _ _ 1 c₁ c₂ hNative hB₁ hB₂⟩

end AnabelianGeometry.WeightFiltration
