module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelPreimageData
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.GenusZero.PuncturedCurves.RationalConfigurationWeakIsom

/-!
# The original marked quotient at the actual finite rational models

The pointed model isomorphisms and the constant-cover comparisons identify
the same two retained preimages. They transport the specified original marked
map to the aligned generic points of the split models and give its exact
formula on both representatives.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicCurve
open ProCGroups ProCGroups.ProC
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

open AlgebraicGeometry.SmoothProperCurve AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

local instance compactSplitModelProjectionKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- At the aligned ambient points the finite model comparison uses the actual
pointed morphisms. On these representatives it recovers the specified original
marked equivalence through the two native constant-cover corrections. -/
theorem exists_rationalModel_proPMetabelian_pointed_transport
    (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [Infinite E] [hSepE : IsSepClosure E κ]
    [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (p : ℕ) [Fact p.Prime]
    {X₁ X₂ : Scheme} [hX₁ : ConnectedSpace X₁] [hX₂ : ConnectedSpace X₂]
    (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    [hGeom₁ : GeometricallyConnected f₁] [hGeom₂ : GeometricallyConnected f₂]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (xi₁ : Spec (.of Ω₁) ⟶ X₁) (xi₂ : Spec (.of Ω₂) ⟶ X₂)
    (s₁ s₂ : Finset (Projectivization E (E × E)))
    [Algebra (originalFieldGeometricScheme E κ s₁).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme E κ s₂).functionField Ω₂]
    (J₁ : ((pullback f₁).obj (originalConstantFieldCover k E)).left ≅
      (rationalConfigurationOpen s₁ : Scheme))
    (J₂ : ((pullback f₂).obj (originalConstantFieldCover k E)).left ≅
      (rationalConfigurationOpen s₂ : Scheme))
    (hJ₁ : J₁.hom ≫ ((rationalConfigurationOpen s₁).ι ≫ π E 1) =
      Limits.pullback.fst (originalConstantFieldCover k E).hom f₁)
    (hJ₂ : J₂.hom ≫ ((rationalConfigurationOpen s₂).ι ≫ π E 1) =
      Limits.pullback.fst (originalConstantFieldCover k E).hom f₂) :
    let π₁ := arithmeticFundamentalGroupHom k κ f₁ xi₁
    let π₂ := arithmeticFundamentalGroupHom k κ f₂ xi₂
    let x₁ := arithmeticConstantFieldLift k E κ f₁ xi₁
    let x₂ := arithmeticConstantFieldLift k E κ f₂ xi₂
    let y₁ := rationalConfigurationArithmeticBasePoint E κ s₁ Ω₁
    let y₂ := rationalConfigurationArithmeticBasePoint E κ s₂ Ω₂
    let g₁ := (rationalConfigurationOpen s₁).ι ≫ π E 1
    let g₂ := (rationalConfigurationOpen s₂).ι ≫ π E 1
    let q₁ := arithmeticFundamentalGroupHom E κ g₁ y₁
    let q₂ := arithmeticFundamentalGroupHom E κ g₂ y₂
    let G := nativeConstantCoverFixingGroup k κ E
    let aE : G ≃ₜ* Gal(κ/E) := KummerTheory.fixingSubgroupContinuousEquiv E
    let I₁ := constantCoverGroupEquivArithmeticPreimage k κ E f₁ xi₁ G rfl
    let I₂ := constantCoverGroupEquivArithmeticPreimage k κ E f₂ xi₂ G rfl
    ∀ (hx₁ : x₁ ≫ J₁.hom = y₁) (hx₂ : x₂ ≫ J₂.hom = y₂)
        (Φ : ArithmeticProPMetabelianQuotient p π₁ ≃ₜ*
        ArithmeticProPMetabelianQuotient p π₂),
      (∀ z, arithmeticProPMetabelianProjection p π₂ (Φ z) =
        arithmeticProPMetabelianProjection p π₁ z) →
      ∃ (c₁ : arithmeticPreimage π₁ G) (c₂ : arithmeticPreimage π₂ G)
        (β : ArithmeticProPMetabelianQuotient p q₁ ≃ₜ*
          ArithmeticProPMetabelianQuotient p q₂),
        reparametrizedArithmetic π₁ G aE c₁ =
          arithmeticConstantFieldComparisonOverE k E κ f₁ xi₁ ∧
        reparametrizedArithmetic π₂ G aE c₂ =
          arithmeticConstantFieldComparisonOverE k E κ f₂ xi₂ ∧
        (∀ z, arithmeticProPMetabelianProjection p q₂ (β z) =
          arithmeticProPMetabelianProjection p q₁ z) ∧
        ∀ (a : π₁ᵉᵗ(x₁)) (b : π₁ᵉᵗ(x₂)),
          β (arithmeticProPMetabelianMk p q₁
              (pointedFundamentalGroupHom J₁.hom x₁ y₁ hx₁ a)) =
            arithmeticProPMetabelianMk p q₂
              (pointedFundamentalGroupHom J₂.hom x₂ y₂ hx₂ b) ↔
          Φ (arithmeticProPMetabelianMk p π₁ (c₁ * I₁ a * c₁⁻¹).val) =
            arithmeticProPMetabelianMk p π₂ (c₂ * I₂ b * c₂⁻¹).val := by
  intro π₁ π₂ x₁ x₂ y₁ y₂ g₁ g₂ q₁ q₂ G aE I₁ I₂ hx₁ hx₂ Φ hΦ
  let C := nativePointedRationalModelPairPreimages k κ E p f₁ f₂ xi₁ xi₂ s₁ s₂ J₁ J₂ hJ₁ hJ₂
    hx₁ hx₂ (hSepE := hSepE) (hFE := hFE) (hX₁ := hX₁) (hX₂ := hX₂)
    (hGeom₁ := hGeom₁) (hGeom₂ := hGeom₂)
  let F₁ := arithmeticProPMetabelianProjection p π₁
  let F₂ := arithmeticProPMetabelianProjection p π₂
  let R₁ := (arithmeticProPMetabelianProjection p q₁).toMonoidHom
  let R₂ := (arithmeticProPMetabelianProjection p q₂).toMonoidHom
  let r := (nativeConstantCoverRestriction k κ E).toMonoidHom
  have hr : Function.Injective r := nativeConstantCoverRestriction_injective k κ E
  let e : OverQuotientEquiv F₁.toMonoidHom F₂.toMonoidHom := ⟨Φ, hΦ⟩
  let β : OverQuotientEquiv R₁ R₂ :=
    OverQuotientEquiv.transportThroughMarkedModels F₁ F₂ G.toSubgroup R₁ R₂ r hr
      C.1.comparison C.2.comparison e
  let D₁ := nativeConstantCoverProPMetabelianData k κ E p f₁ xi₁
    (hSepE := hSepE) (hFE := hFE) (hX := hX₁) (hGeom := hGeom₁)
  let D₂ := nativeConstantCoverProPMetabelianData k κ E p f₂ xi₂
    (hSepE := hSepE) (hFE := hFE) (hX := hX₂) (hGeom := hGeom₂)
  refine ⟨D₁.full.correction, D₂.full.correction, β.val,
    D₁.full.correctionLabel, D₂.full.correctionLabel, β.property, ?_⟩
  intro a b
  exact MarkedModelPreimageRepresentatives.transport_apply_eq_iff
    F₁ F₂ G.toSubgroup R₁ R₂ r hr C.1 C.2 e a b

end AnabelianGeometry.WeightFiltration
