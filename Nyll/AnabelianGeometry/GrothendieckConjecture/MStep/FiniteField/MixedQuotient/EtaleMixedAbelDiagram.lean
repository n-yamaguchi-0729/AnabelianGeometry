/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.GenericEtaleMixedTransport
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianFinitePointDescent
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryOpen
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricJacobian
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameGeneralizedJacobianKernel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedEquivariantAbelDiagram
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.GenericTameFirstComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.JacobianVarieties.Generalized.Construction
public import Nyll.JacobianVarieties.Generalized.ModulusAbelDifferenceBaseChange
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # The full Abel diagram of a marked étale mixed isomorphism with hyperbolic source -/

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
local notation "J₁" => CommGrp.X (groupScheme c D₁)
local notation "J₂" => CommGrp.X (groupScheme d D₂)
local notation "i₁" => tameBoundaryComplementHom c j D₁ hD₁
local notation "i₂" => tameBoundaryComplementHom d i D₂ hD₂

/-- A marked étale mixed isomorphism with hyperbolic source induces a full
geometric Abel diagram. The curves may be proper or punctured, including type
(1,1). The comparison on each stage uses one tame isomorphism whose first
quotient is the descent of the given étale first quotient at the generic points. -/
theorem exists_markedEtaleMixed_abelDiagram_of_hyperbolic
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hHyper : 2 < 2 * g₁ + r₁)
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
      (∃ E : IntermediateField k κ, FiniteDimensional k E ∧
        ∃ (b₁ : S[E] ⟶ O₁) (b₂ : S[E] ⟶ O₂),
          w (intermediateFieldPointMap E ≫ b₁) = intermediateFieldPointMap E ≫ b₂) ∧
      ∃! ψ : (Sκ ⟶ J₁) ≃* (Sκ ⟶ J₂),
        (∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E) (P : S[E] ⟶ J₁),
          ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫
            (let _ : FiniteDimensional k E := hE
             originalMarkedJacobianEquiv_atStage
               k κ c d j i Ω₁ Ω₂ tau Φ hΦ D₁ D₂ hD₁ hD₂ E P)) ∧
        (∀ P Q : Sκ ⟶ O₁,
          ψ (modulusAbelDifferencePoint c D₁ (P ≫ i₁) (Q ≫ i₁)) =
            modulusAbelDifferencePoint d D₂ (w P ≫ i₂) (w Q ≫ i₂)) ∧
        (∀ (τ : Gal(κ/k)) (z : Sκ ⟶ J₁),
          ψ (originalPointCoefficientMap τ ≫ z) = originalPointCoefficientMap τ ≫ ψ z) ∧
        ∀ b : Sκ ⟶ O₁,
          ψ '' Set.range (fun P : Sκ ⟶ O₁ =>
            modulusAbelDifferencePoint c D₁ (P ≫ i₁) (b ≫ i₁)) =
          Set.range (fun P : Sκ ⟶ O₂ =>
            modulusAbelDifferencePoint d D₂ (P ≫ i₂) (w b ≫ i₂)) := by
  intro hk hκ hx hy hX hY hc hd hNC hND hNX hNY hNoC hNoD hNoX hNoY
    hcc hcd hsX hsY hgX hgY hcx hcy η₁ η₂ a₁ a₂ t₁ t₂ u₁ u₂ A tau
  obtain ⟨ℓ, hℓ, hprime, hu⟩ := hPrime
  have hne : ℓ ≠ ringChar k := fun h => hu.ne_zero
    ((congrArg (fun n : ℕ => (n : k)) h).trans (CharP.cast_eq_zero k (ringChar k)))
  have hmem : ℓ ∈ tau := ⟨hℓ, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  have hsub : tau ⊆ sigma := fun _ h => h.1
  have hp : ringChar k ∉ tau := fun h => h.2 rfl
  obtain ⟨Φ, hΦ, -, hfirst⟩ := exists_genericTameMixedEquiv_first_of_subset
    k κ c d j i hsub hp ⟨ℓ, hmem, hprime⟩ hHyper A.val A.property
  refine ⟨Φ, hΦ, hfirst, ?_⟩
  exact exists_markedEquivariantAbelDiagram_of_hyperbolic
    k κ c d j i tau Φ hΦ ⟨ℓ, hmem, hprime, hu⟩ hHyper

end EtaleFundamentalGroups.Tame
