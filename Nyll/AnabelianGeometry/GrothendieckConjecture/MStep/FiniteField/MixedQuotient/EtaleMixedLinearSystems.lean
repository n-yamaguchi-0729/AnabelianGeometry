/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelKernel
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedAbelDiagram
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedHyperbolicType

/-!
# Linear systems determined by a marked étale mixed quotient

The Galois-equivariant Abel diagram supplies both the toric kernel
comparison and the missing compact places. No base point over the
ground field is needed, and the boundary can be empty.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.GeneralizedJacobian EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField
open ProCGroups.Abelian.MixedAbelianProSigma

open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
  [Algebra k κ] [IsSepClosure k κ]
  {C D X Y : Scheme} [IsIntegral C] [IsIntegral D]
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
  [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  [GeometricallyIntegral c] [GeometricallyIntegral d]
  (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
  {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "π₂" => arithmeticFundamentalGroupHom k κ (i ≫ d) y
local notation "g₁" => SmoothProperCurve.geometricGenus k c
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c j)

local notation "Ω₁" => SeparableClosure X.functionField
local notation "Ω₂" => SeparableClosure Y.functionField
local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "S[" E "]" => Over.mk (Spec.algebraMap k E)
local notation "O₁" => Over.mk (j ≫ c)
local notation "O₂" => Over.mk (i ≫ d)
local notation "D₁" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor c j))
local notation "D₂" => Subtype.val (Sigma.snd (tameBoundaryRelativeDivisor d i))
local notation "hD₁" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor c j))
local notation "hD₂" => Subtype.property (Sigma.snd (tameBoundaryRelativeDivisor d i))

open AlgebraicCurve AlgebraicCurve.Divisor CategoryTheory.Limits
open AlgebraicGeometry.SmoothProperCurve
local notation "F₁" => Scheme.functionField (pullback c (specMap k κ))
local notation "F₂" => Scheme.functionField (pullback d (specMap k κ))
local notation "M₁" => literalCurveModel (baseChange k c κ)
local notation "M₂" => literalCurveModel (baseChange k d κ)

/-- For any positive genus the original marked étale isomorphism
determines a correspondence preserving every complete linear system
and all imposed conditions. It induces the marked point maps over
every finite extension for the same comparison on the first quotient. -/
theorem exists_markedEtaleMixed_linearSystems_of_positiveGenus
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (hHyper : 2 < 2 * g₁ + r₁) (hg : 0 < g₁)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    let _ : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
    let _ : IsSepClosed κ := IsSepClosure.sep_closed k
    let _ : Nonempty X := ⟨x (IsLocalRing.closedPoint Ω)⟩
    let _ : Nonempty Y := ⟨y (IsLocalRing.closedPoint Λ)⟩
    let _ : IsIntegral X := isIntegral_of_isOpenImmersion j
    let _ : IsIntegral Y := isIntegral_of_isOpenImmersion i
    let _ : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    let _ : Smooth d := SmoothOfRelativeDimension.smooth 1 d
    let _ : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral c
    let _ : IsNormalIntegral D := Smooth.isNormalIntegral_of_isIntegral d
    let _ : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral (j ≫ c)
    let _ : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral (i ≫ d)
    let _ : IsNoetherian C := LocallyOfFiniteType.isNoetherian c
    let _ : IsNoetherian D := LocallyOfFiniteType.isNoetherian d
    let _ : IsNoetherian X := LocallyOfFiniteType.isNoetherian j
    let _ : IsNoetherian Y := LocallyOfFiniteType.isNoetherian i
    let _ : GeometricallyConnected c := GeometricallyIrreducible.geometricallyConnected c
    let _ : GeometricallyConnected d := GeometricallyIrreducible.geometricallyConnected d
    let _ : Surjective (j ≫ c) :=
      ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
    let _ : Surjective (i ≫ d) :=
      ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
    let _ : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
    let _ : GeometricallyIntegral (i ≫ d) := GeometricallyIntegral.comp_of_isOpenImmersion i d
    let _ : GeometricallyConnected (j ≫ c) := GeometricallyIrreducible.geometricallyConnected _
    let _ : GeometricallyConnected (i ≫ d) := GeometricallyIrreducible.geometricallyConnected _
    let η₁ := X.genericExtensionMorphism Ω₁
    let η₂ := Y.genericExtensionMorphism Ω₂
    let a₁ := arithmeticFundamentalGroupHom k κ (j ≫ c) η₁
    let a₂ := arithmeticFundamentalGroupHom k κ (i ≫ d) η₂
    let t₁ := tameArithmeticProjection k κ c j η₁
    let t₂ := tameArithmeticProjection k κ d i η₂
    let u₁ := firstMapOverBase a₁ t₁ (tameProjection c j η₁)
      (tameArithmeticProjection_apply_projection k κ c j η₁)
    let u₂ := firstMapOverBase a₂ t₂ (tameProjection d i η₂)
      (tameArithmeticProjection_apply_projection k κ d i η₂)
    let A := genericEtaleMixedTransport k κ (j ≫ c) x (i ≫ d) y sigma e he
    let tau := sigma \ {ringChar k}
    ∃ (Φ : ArithmeticQuotient tau t₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient tau t₂.toMonoidHom.ker)
      (hΦ : ∀ z, arithmeticProjection tau t₂ (Φ z) = arithmeticProjection tau t₁ z),
    (∀ z, firstEquivOfMarked tau t₁ t₂ Φ hΦ (u₁ z) =
      u₂ (firstEquivOfMarked sigma a₁ a₂ A.val A.property z)) ∧
    ∃ w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂),
      (∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E),
        let _ : FiniteDimensional k E := hE
        ∃ e : (S[E] ⟶ O₁) ≃ (S[E] ⟶ O₂),
          OriginalMarkedOpenPointFrobeniusAtStage k κ c d j i tau Φ hΦ E e ∧
          ∀ P, w (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ e P) ∧
      (∀ (τ : Gal(κ/k)) (P : Sκ ⟶ O₁),
        w (originalPointCoefficientMap τ ≫ P) = originalPointCoefficientMap τ ≫ w P) ∧
      let _ : Algebra κ F₁ := (baseToFunctionField (baseChange k c κ)).toAlgebra
      let _ : Algebra κ F₂ := (baseToFunctionField (baseChange k d κ)).toAlgebra
      ∃ f : Place κ F₁ ≃ Place κ F₂,
        (∀ P, f (geometricOpenPlace κ c j D₁ hD₁ P) = geometricOpenPlace κ d i D₂ hD₂ (w P)) ∧
        (∀ v, f v ∈
            (CurveModel.functionFieldModulus M₂ ((D₂).changeBaseOfIdentity (specMap k κ))).support ↔
          v ∈
          (CurveModel.functionFieldModulus M₁ ((D₁).changeBaseOfIdentity (specMap k κ))).support) ∧
        (∀ A : Divisor κ F₁, IsPrincipal (Finsupp.domCongr f A) ↔ A.IsPrincipal) ∧
        (∀ A : Divisor κ F₁, ell (Finsupp.domCongr f A) = ell A) ∧
        ∀ A B : Divisor κ F₁, Finsupp.domCongr f '' {H ∈ completeLinearSystem A | B ≤ H} =
          {H ∈ completeLinearSystem (Finsupp.domCongr f A) | Finsupp.domCongr f B ≤ H} := by
  intro hk hκ hx hy hX hY hc hd hNC hND hNX hNY hNoC hNoD hNoX hNoY
    hcc hcd hsX hsY hgX hgY hcx hcy η₁ η₂ a₁ a₂ t₁ t₂ u₁ u₂ A tau
  have htype := (finiteField_markedMixed_hyperbolic_iff_and_type
    k κ c d j i x y sigma hPrime e he).2 hHyper
  have hg' := congrArg Prod.fst htype
  obtain ⟨ℓ, hℓ, hprime, hne⟩ := hPrime
  have hu : IsUnit (ℓ : k) := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hdv := (CharP.cast_eq_zero_iff k (ringChar k) ℓ).mp h0
    exact hne (((Nat.dvd_prime hprime).mp hdv).resolve_left (CharP.ringChar_ne_one (R := k))).symm
  obtain ⟨Φ, hΦ, hfirst, w, hwE, hw, -, ψ, ⟨-, hψ, -⟩, -⟩ :=
    exists_markedEtaleMixed_abelDiagram_of_hyperbolic k κ c d j i x y sigma
      ⟨ℓ, hℓ, hprime, hu⟩ hHyper e he
  refine ⟨Φ, hΦ, hfirst, w, hwE, hw, ?_⟩
  have hker := geometricJacobianPic0Kernel_iff_of_equivariant_abel
    κ c d j i D₁ D₂ hD₁ hD₂ w ψ hψ hw
  exact exists_geometricAbelPlaceExtension κ c d j i D₁ D₂ hD₁ hD₂ w ψ hψ hker hg hg'

end EtaleFundamentalGroups.Tame
