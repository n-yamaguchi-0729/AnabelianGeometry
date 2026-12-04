module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFirstChartTransport
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicKummerRecovery

/-! # The native marked cover comparison on its two actual rational charts -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.KummerTheory
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Use the actual marked first quotient maps to retain the original
decomposition conjugacies and primary inertia multiplier on the two rational
charts. Their cusp correspondence is the same given labeling on both. -/
theorem splitMarkedFirstChartComparison
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ]
    (S T : Finset (Projectivization k (k × k))) (τ : S ≃ T)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ S).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ T).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ S).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ T).functionField Ω₂]
    (p : ℕ) [Fact p.Prime]
    {P Q : Type*} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
    (qP : P →* Gal(κ/k)) (qQ : Q →* Gal(κ/k))
    (β : OverQuotientEquiv qP qQ)
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p]) (D₁ : S → Subgroup P) (D₂ : T → Subgroup Q)
    (hD : ∀ v : S, ∃ c : Q,
      (D₁ v).map β.val.toMonoidHom = (D₂ (τ v)).map (MulAut.conj c).toMonoidHom)
    (I₁ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ S) → ℤ_[p] → qP.ker)
    (I₂ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ T) → ℤ_[p] → qQ.ker) :
    let q₁ := (rationalConfigurationArithmeticProPAbelianProjection k κ S Ω₁ p).toMonoidHom
    let q₂ := (rationalConfigurationArithmeticProPAbelianProjection k κ T Ω₂ p).toMonoidHom
    let τB := (rationalConfigurationBoundaryPlaceEquiv k κ S).symm.trans
      (τ.trans (rationalConfigurationBoundaryPlaceEquiv k κ T))
    ∀ (f : OverQuotientEquiv qP q₁) (g : OverQuotientEquiv qQ q₂),
      (∀ v : S, ∃ a, (D₁ v).map f.val.toMonoidHom =
        (rationalConfigurationProPAbelianDecomposition k κ S Ω₁ p v).map
          (MulAut.conj a).toMonoidHom) →
      (∀ v : T, ∃ b, (D₂ v).map g.val.toMonoidHom =
        (rationalConfigurationProPAbelianDecomposition k κ T Ω₂ p v).map
          (MulAut.conj b).toMonoidHom) →
      (∀ v z, rationalConfigurationArithmeticProPAbelianKernelEquiv k κ S Ω₁ p
          (rationalConfigurationPrimaryBoundaryHom k κ S Ω₁ p v (e (Multiplicative.ofAdd z))) =
        kernelContinuousMulEquiv f.val qP q₁ f.property (I₁ v z)) →
      (∀ v z, rationalConfigurationArithmeticProPAbelianKernelEquiv k κ T Ω₂ p
          (rationalConfigurationPrimaryBoundaryHom k κ T Ω₂ p v (e (Multiplicative.ofAdd z))) =
        kernelContinuousMulEquiv g.val qQ q₂ g.property (I₂ v z)) →
      (∀ v z, kernelContinuousMulEquiv β.val qP qQ β.property (I₁ v z) = I₂ (τB v) (u * z)) →
      let β' := (f.symm.trans β).trans g
      CyclicFirstBoundaryMarking k κ S T τ τB Ω₁ Ω₂ p β'.val β'.property e u := by
  intro q₁ q₂ τB f g hf hg hI₁ hI₂ hβ β'
  unfold CyclicFirstBoundaryMarking
  constructor
  · unfold SplitPrimaryBoundaryMultiplier
    intro v z
    exact OverQuotientEquiv.transport_primary_apply f g β
      (rationalConfigurationArithmeticProPAbelianKernelEquiv k κ S Ω₁ p)
      (rationalConfigurationArithmeticProPAbelianKernelEquiv k κ T Ω₂ p)
      (I₁ v z) (I₂ (τB v) (u * z)) _ _ (hI₁ v z) (hI₂ (τB v) (u * z)) (hβ v z)
  · intro v
    obtain ⟨a, ha⟩ := hf v
    obtain ⟨b, hb⟩ := hg (τ v)
    obtain ⟨c, hc⟩ := hD v
    exact ⟨_, OverQuotientEquiv.transport_cusp_conjugacy f g β
      (D₁ v) (D₂ (τ v)) _ _ c a b hc ha hb⟩

/-- Matching representatives at the original geometric points supply the
whole marked comparison on the actual rational charts. -/
theorem cyclicFirstBoundaryMarking_of_representatives
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ]
    (S T : Finset (Projectivization k (k × k))) (τ : S ≃ T)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ S).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ T).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ S).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ T).functionField Ω₂]
    (p : ℕ) [Fact p.Prime]
    (β : rationalConfigurationArithmeticProPAbelianGroup k κ S Ω₁ p ≃ₜ*
      rationalConfigurationArithmeticProPAbelianGroup k κ T Ω₂ p)
    (hβ : ∀ g, rationalConfigurationArithmeticProPAbelianProjection k κ T Ω₂ p (β g) =
      rationalConfigurationArithmeticProPAbelianProjection k κ S Ω₁ p g)
    (τB : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ S) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ T))
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p])
    (hD : ∀ v : S, ∃ c,
      (rationalConfigurationProPAbelianDecomposition k κ S Ω₁ p v).map β.toMonoidHom =
        (rationalConfigurationProPAbelianDecomposition k κ T Ω₂ p (τ v)).map
          (MulAut.conj c).toMonoidHom) :
    let F₁ := rationalConfigurationArithmeticProPAbelianMk k κ S Ω₁ p
    let F₂ := rationalConfigurationArithmeticProPAbelianMk k κ T Ω₂ p
    let q₁ := rationalConfigurationProPProjection k κ S Ω₁ p
    let q₂ := rationalConfigurationProPProjection k κ T Ω₂ p
    (∀ v z, ∃ (x : rationalConfigurationGeometricGroup k κ S Ω₁)
        (y : rationalConfigurationGeometricGroup k κ T Ω₂),
      TopologicalAbelianization.mk _ (q₁ x) =
        rationalConfigurationPrimaryBoundaryHom k κ S Ω₁ p v (e (Multiplicative.ofAdd z)) ∧
      TopologicalAbelianization.mk _ (q₂ y) =
        rationalConfigurationPrimaryBoundaryHom k κ T Ω₂ p (τB v)
          (e (Multiplicative.ofAdd (u * z))) ∧
      β (F₁ (rationalConfigurationGeometricInclusion k κ S Ω₁ x)) =
        F₂ (rationalConfigurationGeometricInclusion k κ T Ω₂ y)) →
    CyclicFirstBoundaryMarking k κ S T τ τB Ω₁ Ω₂ p β hβ e u := by
  intro F₁ F₂ q₁ q₂ hG
  unfold CyclicFirstBoundaryMarking
  refine ⟨?_, hD⟩
  unfold SplitPrimaryBoundaryMultiplier
  intro v z
  obtain ⟨x, y, hx, hy, hxy⟩ := hG v z
  let α := rationalConfigurationMarkedFirstPrimaryEquiv k κ S Ω₁ p T Ω₂ β hβ
  have he := rationalConfigurationMarkedFirstPrimaryEquiv_apply_mk
    k κ S Ω₁ p T Ω₂ β hβ x y hxy
  exact (congrArg α hx.symm).trans (he.trans hy)

end AnabelianGeometry.WeightFiltration
