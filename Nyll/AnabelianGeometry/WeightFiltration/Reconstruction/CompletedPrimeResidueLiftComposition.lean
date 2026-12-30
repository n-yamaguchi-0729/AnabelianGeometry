/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimeResidueIsoOfCompletedFrobenius
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiftedCompletedResidueReconstruction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.NativeParameterLiftAtOriginalPlace
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedFrobeniusComparison

/-! # Lift the prime-residue reconstruction on its original models -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open NumberField IsDedekindDomain
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

variable (k F K L kₛ κ : Type)
  [Field k] [Field F] [Field K] [Field L] [Field kₛ] [Field κ]
  [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [Algebra K L]
  [IsSepClosure k K] [Fintype kₛ] [Algebra kₛ κ] [IsAlgClosure kₛ κ]
  [IsSepClosure kₛ κ] [IsAlgClosed κ]
  {A R X Y XF YF C D U V Q₁ Q₂ W₁ W₂ : Scheme}
  [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  (fF : XF ⟶ Spec (.of F)) (gF : YF ⟶ Spec (.of F))
  (pF : XF ⟶ X) (qF : YF ⟶ Y)
  (hX : IsPullback fF pF (Spec.algebraMap k F) f)
  (hY : IsPullback gF qF (Spec.algebraMap k F) g)
  (cA : C ⟶ A) (dA : D ⟶ A) (jA : U ⟶ C) (iA : V ⟶ D)
  (b : R ⟶ A) (η : Spec (.of F) ⟶ A) (ρ : Spec (.of L) ⟶ R)
  (s : Spec (.of kₛ) ⟶ A) (r : Spec (.of κ) ⟶ R)
  (u : XF ⟶ U) (v : YF ⟶ V)
  (hU : IsPullback fF u η (jA ≫ cA)) (hV : IsPullback gF v η (iA ≫ dA))
  (fR : Q₁ ⟶ R) (gR : Q₂ ⟶ R)
  (w₁ : W₁ ⟶ Spec (.of L)) (w₂ : W₂ ⟶ Spec (.of L))
  (a₁ : W₁ ⟶ Q₁) (a₂ : W₂ ⟶ Q₂)

local notation "bF" => Spec.algebraMap k F
local notation "bK" => Spec.algebraMap k K
local notation "δ" => Spec.algebraMap F K
local notation "γ" => Spec.algebraMap K L
local notation "β" => Spec.algebraMap kₛ κ
local notation "fA" => jA ≫ cA
local notation "gA" => iA ≫ dA
local notation "c₁" => pullback.fst s cA
local notation "c₂" => pullback.fst s dA
local notation "i₁" => coefficientModelMap s cA jA
local notation "i₂" => coefficientModelMap s dA iA
local notation "fₛ" => i₁ ≫ c₁
local notation "gₛ" => i₂ ≫ c₂

local notation "πX[" t "]" => arithmeticFundamentalGroupHom k K f (t ≫ pullback.snd bK f)
local notation "πY[" t "]" => arithmeticFundamentalGroupHom k K g (t ≫ pullback.snd bK g)

include hX hY hU hV in
/-- The residue isomorphism produced by the paired Frobenius comparison lifts
on the original integral opens and realizes their original full abelian map
modulo the exponent. Both steps use the same residue representatives. -/
theorem exists_originalGenericIso_of_completedPrimeFieldResidue_of_hyperbolic
    (J₁ : pullback r fR ≅ pullback β fₛ) (J₂ : pullback r gR ≅ pullback β gₛ)
    [IsIntegral (pullback s cA : Scheme)] [IsNormalIntegral (pullback s cA : Scheme)]
    [IsIntegral (pullback s dA : Scheme)] [IsNormalIntegral (pullback s dA : Scheme)]
    [IsIntegral (pullback s fA : Scheme)] [IsNormalIntegral (pullback s fA : Scheme)]
    [IsIntegral (pullback s gA : Scheme)] [IsNormalIntegral (pullback s gA : Scheme)]
    [IsLocallyNoetherian (pullback s fA : Scheme)]
    [IsLocallyNoetherian (pullback s gA : Scheme)]
    [CompactSpace (pullback s fA : Scheme)] [QuasiSeparatedSpace (pullback s fA : Scheme)]
    [CompactSpace (pullback s gA : Scheme)] [QuasiSeparatedSpace (pullback s gA : Scheme)]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected c₁] [IsOpenImmersion i₁] [GeometricallyConnected fₛ]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [GeometricallyConnected c₂] [IsOpenImmersion i₂] [GeometricallyConnected gₛ]
    [ConnectedSpace W₂] [ConnectedSpace (pullback r gR : Scheme)]
    [ConnectedSpace (pullback β gₛ : Scheme)]
    [ConnectedSpace (pullback bK f : Scheme)] [ConnectedSpace (pullback bK g : Scheme)]
    {Ω₁ Ω₂ Λ₁ Λ₂ Ξ₁ Ξ₂ : Type}
    [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂] [Field Ξ₁] [Field Ξ₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    [IsSepClosed Ξ₁] [IsSepClosed Ξ₂]
    (x₁ : Spec (.of Ω₁) ⟶ W₁) (x₂ : Spec (.of Ω₂) ⟶ W₂)
    (y₁ : Spec (.of Λ₁) ⟶ pullback r fR) (y₂ : Spec (.of Λ₂) ⟶ pullback r gR)
    (x : Spec (.of Ξ₁) ⟶ pullback bK f) (y : Spec (.of Ξ₂) ⟶ pullback bK g)
    (S₁ : OriginalCompletedCurveProjectionSquares fA b δ γ ρ s r β fF u pF
      (pullback.snd bK f) (pullback.fst bK f) fR w₁ a₁ fₛ J₁)
    (S₂ : OriginalCompletedCurveProjectionSquares gA b δ γ ρ s r β gF v qF
      (pullback.snd bK g) (pullback.fst bK g) gR w₂ a₂ gₛ J₂)
    (hLift : MarkedResidueOpenIsomorphismsLift s cA dA jA iA)
    (p N : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    [Finite (TopologicalAbelianization π₁ᵉᵗ(y) ⧸
      (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range)]
    [CharP kₛ p] (hcard : Nat.card kₛ = p)
    (sigma : Set ℕ) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (hmem : ℓ ∈ sigma)
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus kₛ c₁ + Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ i₁))
    (hExc : (SmoothProperCurve.geometricGenus kₛ c₁,
      Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ i₁)) ≠ (1, 1))
    (Φ : ArithmeticQuotient sigma (πX[x]).ker ≃ₜ* ArithmeticQuotient sigma (πY[y]).ker)
    (hΦ : ∀ z, arithmeticProjection sigma πY[y] (Φ z) = arithmeticProjection sigma πX[x] z)
    {J : Type} [Monoid J] (inertia : J →* Gal(K/k)) (σ : Gal(K/k))
    {T₁ T₂ G₁ G₂ : Type 1} [Group T₁] [Group T₂] [Group G₁] [Group G₂]
    [TopologicalSpace T₁] [TopologicalSpace T₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
    [IsTopologicalGroup T₁] [IsTopologicalGroup T₂]
    [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    [T2Space T₁] [T2Space T₂] [T2Space G₁] [T2Space G₂]
    [CompactSpace T₁] [CompactSpace T₂] [CompactSpace G₁] [CompactSpace G₂]
    [TotallyDisconnectedSpace T₁] [TotallyDisconnectedSpace T₂]
    [TotallyDisconnectedSpace G₁] [TotallyDisconnectedSpace G₂]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₁)]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₂)]
    (a : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y)) :
    let v₁ := y₁ ≫ J₁.hom
    let v₂ := y₂ ≫ J₂.hom
    let q₁ := pullback.snd β fₛ
    let q₂ := pullback.snd β gₛ
    let P₁ := tameArithmeticProjection kₛ κ c₁ i₁ (v₁ ≫ q₁)
    let P₂ := tameArithmeticProjection kₛ κ c₂ i₂ (v₂ ≫ q₂)
    let φ := (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ)⁻¹
    ∀ (D₁ : OriginalCompletedFrobeniusComparison k K f x p sigma inertia P₁ σ φ
        (T := T₁) (U := G₁))
      (D₂ : OriginalCompletedFrobeniusComparison k K g y p sigma inertia P₂ σ φ
        (T := T₂) (U := G₂))
      (_M₁ : CompletedCurveAbelianSpecializationLift a₁ (pullback.snd r fR) S₁.original
        J₁ x₁ y₁ x p P₁ (fundamentalGroupHom q₁ v₁) (tameProjection c₁ i₁ (v₁ ≫ q₁))
        D₁.geometricResidue D₁.specializeAbelian)
      (_M₂ : CompletedCurveAbelianSpecializationLift a₂ (pullback.snd r gR) S₂.original
        J₂ x₂ y₂ y p P₂ (fundamentalGroupHom q₂ v₂) (tameProjection c₂ i₂ (v₂ ≫ q₂))
        D₂.geometricResidue D₂.specializeAbelian),
    Function.Surjective D₂.specializeAbelian →
    D₂.action = (MixedAbelianProSigma.congr sigma a).toMulEquiv →
    (∀ z : TopologicalAbelianization π₁ᵉᵗ(y),
      let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range
      Q (TopologicalAbelianization.congr a z) = Q z) →
    ∃ (G : pullback bF f ≅ pullback bF g)
      (hG : G.hom ≫ pullback.fst bF g = pullback.fst bF f),
      let Gbar := constantCoverIsoScalarExtension k F K f g G hG
      ∃ t : fiber (x ≫ Gbar.hom) ≅ fiber y, ∀ z,
        let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range
        Q (geometricAbelianMap x y Gbar.hom t z) =
          Q (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z) := by
  intro v₁ v₂ q₁ q₂ P₁ P₂ φ D₁ D₂ M₁ M₂ hSurj hAction hFix
  obtain ⟨B, T, H, hH, hOpen, hBase, hSpec, hGC⟩ :=
    exists_primeResidueIso_of_hyperbolic k K f g x y p sigma inertia
      kₛ κ hcard ℓ hℓ hℓp hmem Φ hΦ c₁ c₂ i₁ i₂ hHyper hExc
      v₁ v₂ M₁.residueTame M₂.residueTame σ N a D₁ D₂
      M₁.residueRepresentative M₂.residueRepresentative hSurj hAction hFix
  obtain ⟨I, hI, hSquare⟩ := hLift T H hOpen hBase
  have h₁ : fₛ = pullback.fst s fA := pullback.lift_fst _ _ _
  have h₂ : gₛ = pullback.fst s gA := pullback.lift_fst _ _ _
  exact exists_originalGenericIso_modPowers_of_completedResidue
    k F K L f g fF gF pF qF hX hY fA gA b η ρ s r β u v hU hV fR gR w₁ w₂ a₁ a₂
    fₛ gₛ h₁ h₂ J₁ J₂ S₁ S₂ I hI H hH hSquare x₁ x₂ y₁ y₂ x y p N hpN
    P₁ P₂ D₁.geometricResidue D₂.geometricResidue
    (fundamentalGroupHom q₁ v₁) (fundamentalGroupHom q₂ v₂)
    (tameProjection c₁ i₁ (v₁ ≫ q₁)) (tameProjection c₂ i₂ (v₂ ≫ q₂))
    D₁.specializeAbelian D₂.specializeAbelian B
    (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ) M₁ M₂ hSpec hGC

include hX hY hU hV in
/-- The comparison for three or more punctures or type (1,2). -/
theorem exists_completedPrimeFieldLift_of_three_or_type_one_two
    (J₁ : pullback r fR ≅ pullback β fₛ) (J₂ : pullback r gR ≅ pullback β gₛ)
    [IsIntegral (pullback s cA : Scheme)] [IsNormalIntegral (pullback s cA : Scheme)]
    [IsIntegral (pullback s dA : Scheme)] [IsNormalIntegral (pullback s dA : Scheme)]
    [IsIntegral (pullback s fA : Scheme)] [IsNormalIntegral (pullback s fA : Scheme)]
    [IsIntegral (pullback s gA : Scheme)] [IsNormalIntegral (pullback s gA : Scheme)]
    [IsLocallyNoetherian (pullback s fA : Scheme)]
    [IsLocallyNoetherian (pullback s gA : Scheme)]
    [CompactSpace (pullback s fA : Scheme)] [QuasiSeparatedSpace (pullback s fA : Scheme)]
    [CompactSpace (pullback s gA : Scheme)] [QuasiSeparatedSpace (pullback s gA : Scheme)]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected c₁] [IsOpenImmersion i₁] [GeometricallyConnected fₛ]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [GeometricallyConnected c₂] [IsOpenImmersion i₂] [GeometricallyConnected gₛ]
    [ConnectedSpace W₂] [ConnectedSpace (pullback r gR : Scheme)]
    [ConnectedSpace (pullback β gₛ : Scheme)]
    [ConnectedSpace (pullback bK f : Scheme)] [ConnectedSpace (pullback bK g : Scheme)]
    {Ω₁ Ω₂ Λ₁ Λ₂ Ξ₁ Ξ₂ : Type}
    [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂] [Field Ξ₁] [Field Ξ₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    [IsSepClosed Ξ₁] [IsSepClosed Ξ₂]
    (x₁ : Spec (.of Ω₁) ⟶ W₁) (x₂ : Spec (.of Ω₂) ⟶ W₂)
    (y₁ : Spec (.of Λ₁) ⟶ pullback r fR) (y₂ : Spec (.of Λ₂) ⟶ pullback r gR)
    (x : Spec (.of Ξ₁) ⟶ pullback bK f) (y : Spec (.of Ξ₂) ⟶ pullback bK g)
    (S₁ : OriginalCompletedCurveProjectionSquares fA b δ γ ρ s r β fF u pF
      (pullback.snd bK f) (pullback.fst bK f) fR w₁ a₁ fₛ J₁)
    (S₂ : OriginalCompletedCurveProjectionSquares gA b δ γ ρ s r β gF v qF
      (pullback.snd bK g) (pullback.fst bK g) gR w₂ a₂ gₛ J₂)
    (hLift : MarkedResidueOpenIsomorphismsLift s cA dA jA iA)
    (p N : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    [Finite (TopologicalAbelianization π₁ᵉᵗ(y) ⧸
      (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range)]
    [CharP kₛ p] (hcard : Nat.card kₛ = p)
    (sigma : Set ℕ) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (hmem : ℓ ∈ sigma)
    (hThree : 3 ≤ Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ i₁) ∨
      (SmoothProperCurve.geometricGenus kₛ c₁,
        Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ i₁)) = (1, 2))
    (Φ : ArithmeticQuotient sigma (πX[x]).ker ≃ₜ* ArithmeticQuotient sigma (πY[y]).ker)
    (hΦ : ∀ z, arithmeticProjection sigma πY[y] (Φ z) = arithmeticProjection sigma πX[x] z)
    {J : Type} [Monoid J] (inertia : J →* Gal(K/k)) (σ : Gal(K/k))
    {T₁ T₂ G₁ G₂ : Type 1} [Group T₁] [Group T₂] [Group G₁] [Group G₂]
    [TopologicalSpace T₁] [TopologicalSpace T₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
    [IsTopologicalGroup T₁] [IsTopologicalGroup T₂]
    [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    [T2Space T₁] [T2Space T₂] [T2Space G₁] [T2Space G₂]
    [CompactSpace T₁] [CompactSpace T₂] [CompactSpace G₁] [CompactSpace G₂]
    [TotallyDisconnectedSpace T₁] [TotallyDisconnectedSpace T₂]
    [TotallyDisconnectedSpace G₁] [TotallyDisconnectedSpace G₂]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₁)]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₂)]
    (a : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y)) :
    type_of% (exists_originalGenericIso_of_completedPrimeFieldResidue_of_hyperbolic
      k F K L kₛ κ f g fF gF pF qF hX hY cA dA jA iA b η ρ s r u v hU hV
      fR gR w₁ w₂ a₁ a₂ J₁ J₂ x₁ x₂ y₁ y₂ x y S₁ S₂ hLift p N hpN
      hcard sigma ℓ hℓ hℓp hmem
      (hyperbolic_of_three_or_type_one_two _ _ hThree)
      (not_one_one_of_three_or_type_one_two _ _ hThree) Φ hΦ inertia σ a
      (T₁ := T₁) (T₂ := T₂) (G₁ := G₁) (G₂ := G₂)) :=
  exists_originalGenericIso_of_completedPrimeFieldResidue_of_hyperbolic
    k F K L kₛ κ f g fF gF pF qF hX hY cA dA jA iA b η ρ s r u v hU hV
    fR gR w₁ w₂ a₁ a₂ J₁ J₂ x₁ x₂ y₁ y₂ x y S₁ S₂ hLift p N hpN
    hcard sigma ℓ hℓ hℓp hmem
    (hyperbolic_of_three_or_type_one_two _ _ hThree)
    (not_one_one_of_three_or_type_one_two _ _ hThree) Φ hΦ inertia σ a
    (T₁ := T₁) (T₂ := T₂) (G₁ := G₁) (G₂ := G₂)

include hX hY hU hV in
/-- The residue isomorphism produced by the paired Frobenius comparison lifts
on the original integral opens and realizes their original full abelian map
modulo the exponent. Both steps use the same residue representatives. -/
theorem exists_originalGenericIso_of_completedPrimeFieldResidue
    (J₁ : pullback r fR ≅ pullback β fₛ) (J₂ : pullback r gR ≅ pullback β gₛ)
    [IsIntegral (pullback s cA : Scheme)] [IsNormalIntegral (pullback s cA : Scheme)]
    [IsIntegral (pullback s dA : Scheme)] [IsNormalIntegral (pullback s dA : Scheme)]
    [IsIntegral (pullback s fA : Scheme)] [IsNormalIntegral (pullback s fA : Scheme)]
    [IsIntegral (pullback s gA : Scheme)] [IsNormalIntegral (pullback s gA : Scheme)]
    [IsLocallyNoetherian (pullback s fA : Scheme)]
    [IsLocallyNoetherian (pullback s gA : Scheme)]
    [CompactSpace (pullback s fA : Scheme)] [QuasiSeparatedSpace (pullback s fA : Scheme)]
    [CompactSpace (pullback s gA : Scheme)] [QuasiSeparatedSpace (pullback s gA : Scheme)]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected c₁] [IsOpenImmersion i₁] [GeometricallyConnected fₛ]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [GeometricallyConnected c₂] [IsOpenImmersion i₂] [GeometricallyConnected gₛ]
    [ConnectedSpace W₂] [ConnectedSpace (pullback r gR : Scheme)]
    [ConnectedSpace (pullback β gₛ : Scheme)]
    [ConnectedSpace (pullback bK f : Scheme)] [ConnectedSpace (pullback bK g : Scheme)]
    {Ω₁ Ω₂ Λ₁ Λ₂ Ξ₁ Ξ₂ : Type}
    [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂] [Field Ξ₁] [Field Ξ₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    [IsSepClosed Ξ₁] [IsSepClosed Ξ₂]
    (x₁ : Spec (.of Ω₁) ⟶ W₁) (x₂ : Spec (.of Ω₂) ⟶ W₂)
    (y₁ : Spec (.of Λ₁) ⟶ pullback r fR) (y₂ : Spec (.of Λ₂) ⟶ pullback r gR)
    (x : Spec (.of Ξ₁) ⟶ pullback bK f) (y : Spec (.of Ξ₂) ⟶ pullback bK g)
    (S₁ : OriginalCompletedCurveProjectionSquares fA b δ γ ρ s r β fF u pF
      (pullback.snd bK f) (pullback.fst bK f) fR w₁ a₁ fₛ J₁)
    (S₂ : OriginalCompletedCurveProjectionSquares gA b δ γ ρ s r β gF v qF
      (pullback.snd bK g) (pullback.fst bK g) gR w₂ a₂ gₛ J₂)
    (hLift : MarkedResidueOpenIsomorphismsLift s cA dA jA iA)
    (p N : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    [Finite (TopologicalAbelianization π₁ᵉᵗ(y) ⧸
      (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range)]
    [CharP kₛ p] (hcard : Nat.card kₛ = p)
    (sigma : Set ℕ) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (hmem : ℓ ∈ sigma)
    (hThree : 3 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ i₁))
    (Φ : ArithmeticQuotient sigma (πX[x]).ker ≃ₜ* ArithmeticQuotient sigma (πY[y]).ker)
    (hΦ : ∀ z, arithmeticProjection sigma πY[y] (Φ z) = arithmeticProjection sigma πX[x] z)
    {J : Type} [Monoid J] (inertia : J →* Gal(K/k)) (σ : Gal(K/k))
    {T₁ T₂ G₁ G₂ : Type 1} [Group T₁] [Group T₂] [Group G₁] [Group G₂]
    [TopologicalSpace T₁] [TopologicalSpace T₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
    [IsTopologicalGroup T₁] [IsTopologicalGroup T₂]
    [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    [T2Space T₁] [T2Space T₂] [T2Space G₁] [T2Space G₂]
    [CompactSpace T₁] [CompactSpace T₂] [CompactSpace G₁] [CompactSpace G₂]
    [TotallyDisconnectedSpace T₁] [TotallyDisconnectedSpace T₂]
    [TotallyDisconnectedSpace G₁] [TotallyDisconnectedSpace G₂]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₁)]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₂)]
    (a : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y)) :
    let v₁ := y₁ ≫ J₁.hom
    let v₂ := y₂ ≫ J₂.hom
    let q₁ := pullback.snd β fₛ
    let q₂ := pullback.snd β gₛ
    let P₁ := tameArithmeticProjection kₛ κ c₁ i₁ (v₁ ≫ q₁)
    let P₂ := tameArithmeticProjection kₛ κ c₂ i₂ (v₂ ≫ q₂)
    let φ := (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ)⁻¹
    ∀ (D₁ : OriginalCompletedFrobeniusComparison k K f x p sigma inertia P₁ σ φ
        (T := T₁) (U := G₁))
      (D₂ : OriginalCompletedFrobeniusComparison k K g y p sigma inertia P₂ σ φ
        (T := T₂) (U := G₂))
      (_M₁ : CompletedCurveAbelianSpecializationLift a₁ (pullback.snd r fR) S₁.original
        J₁ x₁ y₁ x p P₁ (fundamentalGroupHom q₁ v₁) (tameProjection c₁ i₁ (v₁ ≫ q₁))
        D₁.geometricResidue D₁.specializeAbelian)
      (_M₂ : CompletedCurveAbelianSpecializationLift a₂ (pullback.snd r gR) S₂.original
        J₂ x₂ y₂ y p P₂ (fundamentalGroupHom q₂ v₂) (tameProjection c₂ i₂ (v₂ ≫ q₂))
        D₂.geometricResidue D₂.specializeAbelian),
    Function.Surjective D₂.specializeAbelian →
    D₂.action = (MixedAbelianProSigma.congr sigma a).toMulEquiv →
    (∀ z : TopologicalAbelianization π₁ᵉᵗ(y),
      let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range
      Q (TopologicalAbelianization.congr a z) = Q z) →
    ∃ (G : pullback bF f ≅ pullback bF g)
      (hG : G.hom ≫ pullback.fst bF g = pullback.fst bF f),
      let Gbar := constantCoverIsoScalarExtension k F K f g G hG
      ∃ t : fiber (x ≫ Gbar.hom) ≅ fiber y, ∀ z,
        let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range
        Q (geometricAbelianMap x y Gbar.hom t z) =
          Q (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z) := by
  exact exists_completedPrimeFieldLift_of_three_or_type_one_two
    k F K L kₛ κ f g fF gF pF qF hX hY cA dA jA iA b η ρ s r u v hU hV
    fR gR w₁ w₂ a₁ a₂ J₁ J₂ x₁ x₂ y₁ y₂ x y S₁ S₂ hLift p N hpN
    hcard sigma ℓ hℓ hℓp hmem (Or.inl hThree) Φ hΦ inertia σ a

include hX hY hU hV in
/-- Lift a matched prime-field specialization of type (1,2), in any characteristic. -/
theorem exists_originalGenericIso_of_completedPrimeFieldResidue_of_type_one_two
    (J₁ : pullback r fR ≅ pullback β fₛ) (J₂ : pullback r gR ≅ pullback β gₛ)
    [IsIntegral (pullback s cA : Scheme)] [IsNormalIntegral (pullback s cA : Scheme)]
    [IsIntegral (pullback s dA : Scheme)] [IsNormalIntegral (pullback s dA : Scheme)]
    [IsIntegral (pullback s fA : Scheme)] [IsNormalIntegral (pullback s fA : Scheme)]
    [IsIntegral (pullback s gA : Scheme)] [IsNormalIntegral (pullback s gA : Scheme)]
    [IsLocallyNoetherian (pullback s fA : Scheme)]
    [IsLocallyNoetherian (pullback s gA : Scheme)]
    [CompactSpace (pullback s fA : Scheme)] [QuasiSeparatedSpace (pullback s fA : Scheme)]
    [CompactSpace (pullback s gA : Scheme)] [QuasiSeparatedSpace (pullback s gA : Scheme)]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected c₁] [IsOpenImmersion i₁] [GeometricallyConnected fₛ]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [GeometricallyConnected c₂] [IsOpenImmersion i₂] [GeometricallyConnected gₛ]
    [ConnectedSpace W₂] [ConnectedSpace (pullback r gR : Scheme)]
    [ConnectedSpace (pullback β gₛ : Scheme)]
    [ConnectedSpace (pullback bK f : Scheme)] [ConnectedSpace (pullback bK g : Scheme)]
    {Ω₁ Ω₂ Λ₁ Λ₂ Ξ₁ Ξ₂ : Type}
    [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂] [Field Ξ₁] [Field Ξ₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    [IsSepClosed Ξ₁] [IsSepClosed Ξ₂]
    (x₁ : Spec (.of Ω₁) ⟶ W₁) (x₂ : Spec (.of Ω₂) ⟶ W₂)
    (y₁ : Spec (.of Λ₁) ⟶ pullback r fR) (y₂ : Spec (.of Λ₂) ⟶ pullback r gR)
    (x : Spec (.of Ξ₁) ⟶ pullback bK f) (y : Spec (.of Ξ₂) ⟶ pullback bK g)
    (S₁ : OriginalCompletedCurveProjectionSquares fA b δ γ ρ s r β fF u pF
      (pullback.snd bK f) (pullback.fst bK f) fR w₁ a₁ fₛ J₁)
    (S₂ : OriginalCompletedCurveProjectionSquares gA b δ γ ρ s r β gF v qF
      (pullback.snd bK g) (pullback.fst bK g) gR w₂ a₂ gₛ J₂)
    (hLift : MarkedResidueOpenIsomorphismsLift s cA dA jA iA)
    (p N : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    [Finite (TopologicalAbelianization π₁ᵉᵗ(y) ⧸
      (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range)]
    [CharP kₛ p] (hcard : Nat.card kₛ = p)
    (sigma : Set ℕ) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (hmem : ℓ ∈ sigma)
    (hType : (SmoothProperCurve.geometricGenus kₛ c₁,
      Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ i₁)) = (1, 2))
    (Φ : ArithmeticQuotient sigma (πX[x]).ker ≃ₜ* ArithmeticQuotient sigma (πY[y]).ker)
    (hΦ : ∀ z, arithmeticProjection sigma πY[y] (Φ z) = arithmeticProjection sigma πX[x] z)
    {J : Type} [Monoid J] (inertia : J →* Gal(K/k)) (σ : Gal(K/k))
    {T₁ T₂ G₁ G₂ : Type 1} [Group T₁] [Group T₂] [Group G₁] [Group G₂]
    [TopologicalSpace T₁] [TopologicalSpace T₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
    [IsTopologicalGroup T₁] [IsTopologicalGroup T₂]
    [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    [T2Space T₁] [T2Space T₂] [T2Space G₁] [T2Space G₂]
    [CompactSpace T₁] [CompactSpace T₂] [CompactSpace G₁] [CompactSpace G₂]
    [TotallyDisconnectedSpace T₁] [TotallyDisconnectedSpace T₂]
    [TotallyDisconnectedSpace G₁] [TotallyDisconnectedSpace G₂]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₁)]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₂)]
    (a : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y)) :
    let v₁ := y₁ ≫ J₁.hom
    let v₂ := y₂ ≫ J₂.hom
    let q₁ := pullback.snd β fₛ
    let q₂ := pullback.snd β gₛ
    let P₁ := tameArithmeticProjection kₛ κ c₁ i₁ (v₁ ≫ q₁)
    let P₂ := tameArithmeticProjection kₛ κ c₂ i₂ (v₂ ≫ q₂)
    let φ := (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ)⁻¹
    ∀ (D₁ : OriginalCompletedFrobeniusComparison k K f x p sigma inertia P₁ σ φ
        (T := T₁) (U := G₁))
      (D₂ : OriginalCompletedFrobeniusComparison k K g y p sigma inertia P₂ σ φ
        (T := T₂) (U := G₂))
      (_M₁ : CompletedCurveAbelianSpecializationLift a₁ (pullback.snd r fR) S₁.original
        J₁ x₁ y₁ x p P₁ (fundamentalGroupHom q₁ v₁) (tameProjection c₁ i₁ (v₁ ≫ q₁))
        D₁.geometricResidue D₁.specializeAbelian)
      (_M₂ : CompletedCurveAbelianSpecializationLift a₂ (pullback.snd r gR) S₂.original
        J₂ x₂ y₂ y p P₂ (fundamentalGroupHom q₂ v₂) (tameProjection c₂ i₂ (v₂ ≫ q₂))
        D₂.geometricResidue D₂.specializeAbelian),
    Function.Surjective D₂.specializeAbelian →
    D₂.action = (MixedAbelianProSigma.congr sigma a).toMulEquiv →
    (∀ z : TopologicalAbelianization π₁ᵉᵗ(y),
      let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range
      Q (TopologicalAbelianization.congr a z) = Q z) →
    ∃ (G : pullback bF f ≅ pullback bF g)
      (hG : G.hom ≫ pullback.fst bF g = pullback.fst bF f),
      let Gbar := constantCoverIsoScalarExtension k F K f g G hG
      ∃ t : fiber (x ≫ Gbar.hom) ≅ fiber y, ∀ z,
        let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range
        Q (geometricAbelianMap x y Gbar.hom t z) =
          Q (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z) := by
  exact exists_completedPrimeFieldLift_of_three_or_type_one_two
    k F K L kₛ κ f g fF gF pF qF hX hY cA dA jA iA b η ρ s r u v hU hV
    fR gR w₁ w₂ a₁ a₂ J₁ J₂ x₁ x₂ y₁ y₂ x y S₁ S₂ hLift p N hpN
    hcard sigma ℓ hℓ hℓp hmem (Or.inr hType) Φ hΦ inertia σ a

variable [NumberField F]

include hX hY hU hV in
/-- The residue isomorphism produced by the paired Frobenius comparison lifts
on the original integral opens and realizes their original full abelian map
modulo the exponent. Both steps use the same residue representatives. -/
theorem exists_originalGenericIso_of_completedPrimeResidue
    (J₁ : pullback r fR ≅ pullback β fₛ) (J₂ : pullback r gR ≅ pullback β gₛ)
    [IsIntegral (pullback s cA : Scheme)] [IsNormalIntegral (pullback s cA : Scheme)]
    [IsIntegral (pullback s dA : Scheme)] [IsNormalIntegral (pullback s dA : Scheme)]
    [IsIntegral (pullback s fA : Scheme)] [IsNormalIntegral (pullback s fA : Scheme)]
    [IsIntegral (pullback s gA : Scheme)] [IsNormalIntegral (pullback s gA : Scheme)]
    [IsLocallyNoetherian (pullback s fA : Scheme)]
    [IsLocallyNoetherian (pullback s gA : Scheme)]
    [CompactSpace (pullback s fA : Scheme)] [QuasiSeparatedSpace (pullback s fA : Scheme)]
    [CompactSpace (pullback s gA : Scheme)] [QuasiSeparatedSpace (pullback s gA : Scheme)]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected c₁] [IsOpenImmersion i₁] [GeometricallyConnected fₛ]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [GeometricallyConnected c₂] [IsOpenImmersion i₂] [GeometricallyConnected gₛ]
    [ConnectedSpace W₂] [ConnectedSpace (pullback r gR : Scheme)]
    [ConnectedSpace (pullback β gₛ : Scheme)]
    [ConnectedSpace (pullback bK f : Scheme)] [ConnectedSpace (pullback bK g : Scheme)]
    {Ω₁ Ω₂ Λ₁ Λ₂ Ξ₁ Ξ₂ : Type}
    [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂] [Field Ξ₁] [Field Ξ₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    [IsSepClosed Ξ₁] [IsSepClosed Ξ₂]
    (x₁ : Spec (.of Ω₁) ⟶ W₁) (x₂ : Spec (.of Ω₂) ⟶ W₂)
    (y₁ : Spec (.of Λ₁) ⟶ pullback r fR) (y₂ : Spec (.of Λ₂) ⟶ pullback r gR)
    (x : Spec (.of Ξ₁) ⟶ pullback bK f) (y : Spec (.of Ξ₂) ⟶ pullback bK g)
    (S₁ : OriginalCompletedCurveProjectionSquares fA b δ γ ρ s r β fF u pF
      (pullback.snd bK f) (pullback.fst bK f) fR w₁ a₁ fₛ J₁)
    (S₂ : OriginalCompletedCurveProjectionSquares gA b δ γ ρ s r β gF v qF
      (pullback.snd bK g) (pullback.fst bK g) gR w₂ a₂ gₛ J₂)
    (hLift : MarkedResidueOpenIsomorphismsLift s cA dA jA iA)
    (p N : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    [Finite (TopologicalAbelianization π₁ᵉᵗ(y) ⧸
      (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range)]
    (P : HeightOneSpectrum (𝓞 F))
    (hOver : P.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hDegree : P.asIdeal.inertiaDeg ℤ = 1)
    (e : IsLocalRing.ResidueField (P.valuation F).valuationSubring ≃+* kₛ)
    (sigma : Set ℕ) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (hmem : ℓ ∈ sigma)
    (hThree : 3 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ i₁))
    (Φ : ArithmeticQuotient sigma (πX[x]).ker ≃ₜ* ArithmeticQuotient sigma (πY[y]).ker)
    (hΦ : ∀ z, arithmeticProjection sigma πY[y] (Φ z) = arithmeticProjection sigma πX[x] z)
    {J : Type} [Monoid J] (inertia : J →* Gal(K/k)) (σ : Gal(K/k))
    {T₁ T₂ G₁ G₂ : Type 1} [Group T₁] [Group T₂] [Group G₁] [Group G₂]
    [TopologicalSpace T₁] [TopologicalSpace T₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
    [IsTopologicalGroup T₁] [IsTopologicalGroup T₂]
    [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    [T2Space T₁] [T2Space T₂] [T2Space G₁] [T2Space G₂]
    [CompactSpace T₁] [CompactSpace T₂] [CompactSpace G₁] [CompactSpace G₂]
    [TotallyDisconnectedSpace T₁] [TotallyDisconnectedSpace T₂]
    [TotallyDisconnectedSpace G₁] [TotallyDisconnectedSpace G₂]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₁)]
    [TotallyDisconnectedSpace (TopologicalAbelianization G₂)]
    (a : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y)) :
    let v₁ := y₁ ≫ J₁.hom
    let v₂ := y₂ ≫ J₂.hom
    let q₁ := pullback.snd β fₛ
    let q₂ := pullback.snd β gₛ
    let P₁ := tameArithmeticProjection kₛ κ c₁ i₁ (v₁ ≫ q₁)
    let P₂ := tameArithmeticProjection kₛ κ c₂ i₂ (v₂ ≫ q₂)
    let φ := (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ)⁻¹
    ∀ (D₁ : OriginalCompletedFrobeniusComparison k K f x p sigma inertia P₁ σ φ
        (T := T₁) (U := G₁))
      (D₂ : OriginalCompletedFrobeniusComparison k K g y p sigma inertia P₂ σ φ
        (T := T₂) (U := G₂))
      (_M₁ : CompletedCurveAbelianSpecializationLift a₁ (pullback.snd r fR) S₁.original
        J₁ x₁ y₁ x p P₁ (fundamentalGroupHom q₁ v₁) (tameProjection c₁ i₁ (v₁ ≫ q₁))
        D₁.geometricResidue D₁.specializeAbelian)
      (_M₂ : CompletedCurveAbelianSpecializationLift a₂ (pullback.snd r gR) S₂.original
        J₂ x₂ y₂ y p P₂ (fundamentalGroupHom q₂ v₂) (tameProjection c₂ i₂ (v₂ ≫ q₂))
        D₂.geometricResidue D₂.specializeAbelian),
    Function.Surjective D₂.specializeAbelian →
    D₂.action = (MixedAbelianProSigma.congr sigma a).toMulEquiv →
    (∀ z : TopologicalAbelianization π₁ᵉᵗ(y),
      let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range
      Q (TopologicalAbelianization.congr a z) = Q z) →
    ∃ (G : pullback bF f ≅ pullback bF g)
      (hG : G.hom ≫ pullback.fst bF g = pullback.fst bF f),
      let Gbar := constantCoverIsoScalarExtension k F K f g G hG
      ∃ t : fiber (x ≫ Gbar.hom) ≅ fiber y, ∀ z,
        let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range
        Q (geometricAbelianMap x y Gbar.hom t z) =
          Q (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hcard, hchar, _⟩ := degreeOnePlace_primeResidue_reconstructionInputs
    F P p hp hOver hDegree kₛ e ℓ hℓ hℓp sigma hmem
  let _ : CharP kₛ p := hchar
  exact exists_originalGenericIso_of_completedPrimeFieldResidue
    k F K L kₛ κ f g fF gF pF qF hX hY cA dA jA iA b η ρ s r u v hU hV
    fR gR w₁ w₂ a₁ a₂ J₁ J₂ x₁ x₂ y₁ y₂ x y S₁ S₂ hLift p N hpN
    hcard sigma ℓ hℓ hℓp hmem hThree Φ hΦ inertia σ a

end AnabelianGeometry.WeightFiltration
