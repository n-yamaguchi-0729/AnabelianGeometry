module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.FixedNativeCyclicRecovery
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.OriginalPointedCyclicArithmeticFirst
public import Nyll.AnabelianGeometry.KummerTheory.SharedCyclicNativeFirstChart
public import Nyll.AnabelianGeometry.WeightFiltration.SplitPrimaryCharacterLift

/-! # Recovering the split base from its two original pointed cyclic covers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AnabelianGeometry.ArithmeticIsomorphisms
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.WeightFiltration
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

local instance compactSplitCyclicAssemblyKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- Once the original finite character marks and same-prime local
comparison have been computed, recovery uses the first quotient induced
by the marked original comparison and the actual pointed chart isomorphisms. -/
theorem rationalConfiguration_schemeIso_of_pointed_splitCyclicRecovery
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t)
    (a b c : s) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (p r : ℕ) [Fact p.Prime] (hm : 2 < p ^ r) [HasEnoughRootsOfUnity k (p ^ r)]
    (S T : Finset (Projectivization k (k × k))) (E₁ E₂ : Finset k)
    (W₁ : FiniteEtale (rationalConfigurationOpen s : Scheme)) [IsConnected W₁]
    (W₂ : FiniteEtale (rationalConfigurationOpen t : Scheme)) [IsConnected W₂]
    (J₁ : W₁.left ≅ (rationalConfigurationOpen S : Scheme))
    (J₂ : W₂.left ≅ (rationalConfigurationOpen T : Scheme))
    (hJ₁ : J₁.hom ≫ (rationalConfigurationOpen S).ι ≫ π k 1 =
      W₁.hom ≫ (rationalConfigurationOpen s).ι ≫ π k 1)
    (hJ₂ : J₂.hom ≫ (rationalConfigurationOpen T).ι ≫ π k 1 =
      W₂.hom ≫ (rationalConfigurationOpen t).ι ≫ π k 1)
    (x₁ : Spec (.of Ω) ⟶ W₁.left) (x₂ : Spec (.of Ω) ⟶ W₂.left) :
    let m := p ^ r
    let F₁ := (rationalConfigurationOpen s).ι ≫ π k 1
    let F₂ := (rationalConfigurationOpen t).ι ≫ π k 1
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m (by omega)
    let : Algebra (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω t m (by omega)
    let : Algebra (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ S Ω
    let : Algebra (originalFieldGeometricScheme k κ T).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ T Ω
    let : IsAlgClosure (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure k κ S Ω
    let : IsAlgClosure (originalFieldGeometricScheme k κ T).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure k κ T Ω
    let y₁ := rationalConfigurationArithmeticBasePoint k κ s Ω
    let y₂ := rationalConfigurationArithmeticBasePoint k κ t Ω
    let z₁ := rationalConfigurationArithmeticBasePoint k κ S Ω
    let z₂ := rationalConfigurationArithmeticBasePoint k κ T Ω
    let π₁ := rationalConfigurationArithmeticProjection k κ s Ω
    let π₂ := rationalConfigurationArithmeticProjection k κ t Ω
    let q₁ := arithmeticFundamentalGroupHom k κ (W₁.hom ≫ F₁) x₁
    let q₂ := arithmeticFundamentalGroupHom k κ (W₂.hom ≫ F₂) x₂
    let A := rootsOfUnity m κ
    let : TopologicalSpace A := ⊥
    let : DiscreteTopology A := ⟨rfl⟩
    ∀ (hx₁ : x₁ ≫ W₁.hom = y₁) (hx₂ : x₂ ≫ W₂.hom = y₂)
      (hz₁ : x₁ ≫ J₁.hom = z₁) (hz₂ : x₂ ≫ J₂.hom = z₂),
    let i₁ := (pointedFundamentalGroupHom W₁.hom x₁ y₁ hx₁).toMonoidHom
    let i₂ := (pointedFundamentalGroupHom W₂.hom x₂ y₂ hx₂).toMonoidHom
    ∀ (Φ : ArithmeticProPMetabelianQuotient p π₁ ≃ₜ* ArithmeticProPMetabelianQuotient p π₂)
      (_ : ∀ g, arithmeticProPMetabelianProjection p π₂ (Φ g) =
        arithmeticProPMetabelianProjection p π₁ g)
      (χ₁ : ArithmeticProPMetabelianQuotient p π₁ →ₜ* A)
      (χ₂ : ArithmeticProPMetabelianQuotient p π₂ →ₜ* A)
      (t₁ : Torsor A ((fiber y₁).obj W₁)) (t₂ : Torsor A ((fiber y₂).obj W₂))
      (_ : ∀ g y, g • y = t₁.toMulAction.toSMul.smul
        (χ₁ (arithmeticProPMetabelianMk p π₁ g)) y)
      (_ : ∀ g y, g • y = t₂.toMulAction.toSMul.smul
        (χ₂ (arithmeticProPMetabelianMk p π₂ g)) y)
      (e : Multiplicative ℤ_[p] ≃ₜ*
        ((primeToRootsSystem κ κ).inverseLimit ⧸
          proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
      (u : ℤ_[p]ˣ) (_ : ∀ g, χ₂ (Φ g) = χ₁ g ^ ((u : ℤ_[p]).toZModPow r).val)
      (labels : FixedNativeCyclicLabels k k s t τ a b c p r u S T E₁ E₂),
    let τY := labels.projective.matching
    let τB := (rationalConfigurationBoundaryPlaceEquiv k κ S).symm.trans
      (τY.trans (rationalConfigurationBoundaryPlaceEquiv k κ T))
    (∀ (f : OverQuotientEquiv
        (arithmeticFirstProjection (arithmeticProPProjection p q₁)).toMonoidHom
        (rationalConfigurationArithmeticProPAbelianProjection k κ S Ω p).toMonoidHom)
      (g : OverQuotientEquiv
        (arithmeticFirstProjection (arithmeticProPProjection p q₂)).toMonoidHom
        (rationalConfigurationArithmeticProPAbelianProjection k κ T Ω p).toMonoidHom),
      (∀ z, f.val (arithmeticProPFirstMk p q₁ z) =
        rationalConfigurationArithmeticProPAbelianMk k κ S Ω p
          (pointedFundamentalGroupHom J₁.hom x₁ z₁ hz₁ z)) →
      (∀ z, g.val (arithmeticProPFirstMk p q₂ z) =
        rationalConfigurationArithmeticProPAbelianMk k κ T Ω p
          (pointedFundamentalGroupHom J₂.hom x₂ z₂ hz₂ z)) →
      NativeCyclicChartPeripheralData k κ S T τY τB Ω Ω p π₁ π₂ Φ q₁ q₂ i₁ i₂ f g e (u : ℤ_[p])) →
    let H := matchTriplesLinearEquiv a.val b.val c.val (τ a).val (τ b).val (τ c).val
      (Subtype.val_injective.ne hab) (Subtype.val_injective.ne hcb)
      (Subtype.val_injective.ne hca) (Subtype.val_injective.ne (τ.injective.ne hab))
      (Subtype.val_injective.ne (τ.injective.ne hcb))
      (Subtype.val_injective.ne (τ.injective.ne hca))
    u = 1 ∧ (∀ i : s, projectiveLinearEquiv H i.val = (τ i).val) ∧
      ∃ I : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme),
        I.hom ≫ (rationalConfigurationOpen t).ι =
          (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso H).hom ∧ I.hom ≫ F₂ = F₁ := by
  intro m F₁ F₂ closedΩ base₁ base₂ amb₁ amb₂ closure₁ closure₂ y₁ y₂ z₁ z₂
    π₁ π₂ q₁ q₂ A topA discA hx₁ hx₂ hz₁ hz₂ i₁ i₂ Φ hΦ χ₁ χ₂ t₁ t₂ hact₁ hact₂
    e u hχ labels τY τB hperiph H
  let : NeZero m := ⟨by omega⟩
  let d := finitePadicUnitPowerEquiv p r A (HasEnoughRootsOfUnity.natCard_rootsOfUnity κ m) u
  have hd (γ) : χ₂ (Φ γ) = d (χ₁ γ) :=
    (hχ γ).trans (finitePadicUnitPowerEquiv_apply _ _ _ _ _ _).symm
  have β : CyclicCoverFirstComparison p π₁ π₂ Φ q₁ q₂ i₁ i₂ :=
    exists_originalPointedCyclicArithmeticFirstComparison F₁ F₂ W₁ W₂ x₁ x₂ y₁ y₂
      hx₁ hx₂ p χ₁ χ₂ Φ d hd hΦ t₁ t₂ hact₁ hact₂
  let : ConnectedSpace W₁.left := J₁.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  let : ConnectedSpace W₂.left := J₂.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  obtain ⟨f, hf⟩ := exists_rationalConfiguration_nativeCyclicFirstChart
    k κ Ω S (A := W₁.left) (W₁.hom ≫ F₁) J₁ hJ₁ x₁ p hz₁
  obtain ⟨g, hg⟩ := exists_rationalConfiguration_nativeCyclicFirstChart
    k κ Ω T (A := W₂.left) (W₂.hom ≫ F₂) J₂ hJ₂ x₂ p hz₂
  let peripheral := hperiph f g hf hg
  exact rationalConfiguration_schemeIso_of_fixed_nativeCyclicComparison
    k k κ s t τ a b c hab hca hcb p r hm inferInstance u S T E₁ E₂ labels Ω e
    π₁ π₂ Φ q₁ q₂ i₁ i₂ β f g peripheral

end AnabelianGeometry.KummerTheory
