/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedFrobeniusComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimeResidueSpecializationInputs

/-! # Prime-residue reconstruction from the two marked completed specializations -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open NumberField IsDedekindDomain
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X Y : Scheme} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (pullback (Spec.algebraMap k K) g : Scheme)]
  {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k K) g)
  (p : ℕ) [Fact p.Prime] (sigma : Set ℕ)
  {J : Type} [Monoid J] (inertia : J →* Gal(K/k))

local notation "πX" =>
  arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd (Spec.algebraMap k K) f)
local notation "πY" =>
  arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd (Spec.algebraMap k K) g)

variable {T₁ T₂ U₁ U₂ : Type 1} [Group T₁] [Group T₂] [Group U₁] [Group U₂]
  [TopologicalSpace T₁] [TopologicalSpace T₂] [TopologicalSpace U₁] [TopologicalSpace U₂]
  [IsTopologicalGroup T₁] [IsTopologicalGroup T₂] [IsTopologicalGroup U₁] [IsTopologicalGroup U₂]
  [CompactSpace T₁] [CompactSpace T₂] [CompactSpace U₁] [CompactSpace U₂]
  [T2Space T₁] [T2Space T₂] [T2Space U₁] [T2Space U₂]
  [TotallyDisconnectedSpace T₁] [TotallyDisconnectedSpace T₂]
  [TotallyDisconnectedSpace U₁] [TotallyDisconnectedSpace U₂]
  [TotallyDisconnectedSpace (TopologicalAbelianization U₁)]
  [TotallyDisconnectedSpace (TopologicalAbelianization U₂)]

/-- Matching the original arithmetic action on the two specializations
gives a marked prime-residue isomorphism and its comparison modulo the
exponent. The residue action used for lifting is the abelianization of
the very same original specialization square. -/
theorem exists_primeResidueIso_of_hyperbolic
    (kₛ κ : Type) [Field kₛ] [Fintype kₛ] [CharP kₛ p] [Field κ] [Algebra kₛ κ]
    [IsAlgClosed κ] [IsAlgClosure kₛ κ] [IsSepClosure kₛ κ]
    (hcard : Nat.card kₛ = p)
    (ell : ℕ) (hell : ell.Prime) (hne : ell ≠ p) (hmem : ell ∈ sigma)
    (Φ : ArithmeticQuotient sigma (πX).ker ≃ₜ* ArithmeticQuotient sigma (πY).ker)
    (hΦ : ∀ z, arithmeticProjection sigma πY (Φ z) = arithmeticProjection sigma πX z)
    {C₁ V₁ C₂ V₂ : Scheme}
    [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral V₁] [IsNormalIntegral V₁]
    [IsLocallyNoetherian V₁] [CompactSpace V₁] [QuasiSeparatedSpace V₁]
    [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral V₂] [IsNormalIntegral V₂]
    [IsLocallyNoetherian V₂] [CompactSpace V₂] [QuasiSeparatedSpace V₂]
    (c₁ : C₁ ⟶ Spec (.of kₛ)) (c₂ : C₂ ⟶ Spec (.of kₛ))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [GeometricallyConnected c₂]
    (j₁ : V₁ ⟶ C₁) (j₂ : V₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus kₛ c₁ + Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ j₁))
    (hExc : (SmoothProperCurve.geometricGenus kₛ c₁,
      Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ j₁)) ≠ (1, 1))
    {Ωₛ Λₛ : Type} [Field Ωₛ] [Field Λₛ] [IsSepClosed Ωₛ] [IsSepClosed Λₛ]
    (xₛ : Spec (.of Ωₛ) ⟶ pullback (Spec.algebraMap kₛ κ) (j₁ ≫ c₁))
    (yₛ : Spec (.of Λₛ) ⟶ pullback (Spec.algebraMap kₛ κ) (j₂ ≫ c₂))
    (d₁ : π₁ᵉᵗ(xₛ) →ₜ* U₁) (d₂ : π₁ᵉᵗ(yₛ) →ₜ* U₂)
    (σ : Gal(K/k)) (N : ℕ) (a : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y)) :
    let β := Spec.algebraMap kₛ κ
    let b₁ := pullback.snd β (j₁ ≫ c₁)
    let b₂ := pullback.snd β (j₂ ≫ c₂)
    let P₁ := tameArithmeticProjection kₛ κ c₁ j₁ (xₛ ≫ b₁)
    let P₂ := tameArithmeticProjection kₛ κ c₂ j₂ (yₛ ≫ b₂)
    let φ := (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ)⁻¹
    ∀ (D₁ : OriginalCompletedFrobeniusComparison k K f x p sigma inertia P₁ σ φ
        (T := T₁) (U := U₁))
      (D₂ : OriginalCompletedFrobeniusComparison k K g y p sigma inertia P₂ σ φ
        (T := T₂) (U := U₂)),
    (∀ w, (D₁.geometricResidue (d₁ w) : π₁ᵗ(c₁, j₁, xₛ ≫ b₁)) =
      tameProjection c₁ j₁ (xₛ ≫ b₁) (fundamentalGroupHom b₁ xₛ w)) →
    (∀ w, (D₂.geometricResidue (d₂ w) : π₁ᵗ(c₂, j₂, yₛ ≫ b₂)) =
      tameProjection c₂ j₂ (yₛ ≫ b₂) (fundamentalGroupHom b₂ yₛ w)) →
    Function.Surjective D₂.specializeAbelian →
    D₂.action = (MixedAbelianProSigma.congr sigma a).toMulEquiv →
    (∀ z : TopologicalAbelianization (π₁ᵉᵗ(y)),
      let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization (π₁ᵉᵗ(y))) N).range
      Q (TopologicalAbelianization.congr a z) = Q z) →
    let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization P₂.ker) N).range
    ∃ (B : TopologicalAbelianization U₁ ≃ₜ* TopologicalAbelianization U₂)
      (I : C₁ ≅ C₂) (W : V₁ ≅ V₂) (hW : W.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁),
      j₁ ≫ I.hom = W.hom ≫ j₂ ∧ I.hom ≫ c₂ = c₁ ∧
      (∀ z, B (D₁.specializeAbelian z) =
        D₂.specializeAbelian (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z)) ∧
      let Wκ := coefficientBaseChangeSchemeIso β (j₁ ≫ c₁) (j₂ ≫ c₂) W hW
      ∀ (t : fiber (xₛ ≫ Wκ.hom) ≅ fiber yₛ) (z : TopologicalAbelianization (π₁ᵉᵗ(xₛ))),
        Q (TopologicalAbelianization.congr D₂.geometricResidue
            (TopologicalAbelianization.map d₂ (geometricAbelianMap xₛ yₛ Wκ.hom t z))) =
          Q (TopologicalAbelianization.congr D₂.geometricResidue
            (B (TopologicalAbelianization.map d₁ z))) := by
  intro β b₁ b₂ P₁ P₂ φ D₁ D₂ hRep₁ hRep₂ hSurj hAction hFix Q
  have hPaired := exists_residueMixedComparison_of_originalCompletedFrobenius
    k K f x p sigma inertia g y Φ hΦ kₛ κ c₁ c₂ j₁ j₂ (xₛ ≫ b₁) (yₛ ≫ b₂) σ D₁ D₂
  obtain ⟨E, M, B, hCompare, hAb, hSpec⟩ := hPaired
  have hAct := D₂.residueAction
  rw [hAction] at hAct
  have hIso := exists_primeResidueCurveIso_of_primeField_of_hyperbolic p kₛ κ hcard
    ell hell hne sigma hmem c₁ c₂ j₁ j₂ hHyper hExc xₛ yₛ d₁ d₂ N
    D₁.geometricResidue D₂.geometricResidue hRep₁ hRep₂ E.val E.property M B hAb hCompare
    D₂.specialize D₂.specializeAbelian hSurj D₂.abelianSquare a D₂.residueLift D₂.residueLabel
    hAct hFix
  obtain ⟨I, W, hW, hOpen, hBase, hMod⟩ := hIso
  exact ⟨B, I, W, hW, hOpen, hBase, hSpec, hMod⟩

/-- The comparison for three or more punctures or type (1,2). -/
theorem exists_primeResidueIso_of_three_or_type_one_two
    (kₛ κ : Type) [Field kₛ] [Fintype kₛ] [CharP kₛ p] [Field κ] [Algebra kₛ κ]
    [IsAlgClosed κ] [IsAlgClosure kₛ κ] [IsSepClosure kₛ κ]
    (hcard : Nat.card kₛ = p)
    (ell : ℕ) (hell : ell.Prime) (hne : ell ≠ p) (hmem : ell ∈ sigma)
    (Φ : ArithmeticQuotient sigma (πX).ker ≃ₜ* ArithmeticQuotient sigma (πY).ker)
    (hΦ : ∀ z, arithmeticProjection sigma πY (Φ z) = arithmeticProjection sigma πX z)
    {C₁ V₁ C₂ V₂ : Scheme}
    [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral V₁] [IsNormalIntegral V₁]
    [IsLocallyNoetherian V₁] [CompactSpace V₁] [QuasiSeparatedSpace V₁]
    [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral V₂] [IsNormalIntegral V₂]
    [IsLocallyNoetherian V₂] [CompactSpace V₂] [QuasiSeparatedSpace V₂]
    (c₁ : C₁ ⟶ Spec (.of kₛ)) (c₂ : C₂ ⟶ Spec (.of kₛ))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [GeometricallyConnected c₂]
    (j₁ : V₁ ⟶ C₁) (j₂ : V₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
    (hr : 3 ≤ Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ j₁) ∨
      (SmoothProperCurve.geometricGenus kₛ c₁,
        Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ j₁)) = (1, 2))
    {Ωₛ Λₛ : Type} [Field Ωₛ] [Field Λₛ] [IsSepClosed Ωₛ] [IsSepClosed Λₛ]
    (xₛ : Spec (.of Ωₛ) ⟶ pullback (Spec.algebraMap kₛ κ) (j₁ ≫ c₁))
    (yₛ : Spec (.of Λₛ) ⟶ pullback (Spec.algebraMap kₛ κ) (j₂ ≫ c₂))
    (d₁ : π₁ᵉᵗ(xₛ) →ₜ* U₁) (d₂ : π₁ᵉᵗ(yₛ) →ₜ* U₂)
    (σ : Gal(K/k)) (N : ℕ) (a : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y)) :
    type_of% (exists_primeResidueIso_of_hyperbolic
      k K f g x y p sigma inertia kₛ κ hcard ell hell hne hmem Φ hΦ c₁ c₂ j₁ j₂
      (hyperbolic_of_three_or_type_one_two _ _ hr)
      (not_one_one_of_three_or_type_one_two _ _ hr) xₛ yₛ d₁ d₂ σ N a (T₁ := T₁) (T₂ := T₂)) :=
  exists_primeResidueIso_of_hyperbolic
    k K f g x y p sigma inertia kₛ κ hcard ell hell hne hmem Φ hΦ c₁ c₂ j₁ j₂
    (hyperbolic_of_three_or_type_one_two _ _ hr)
    (not_one_one_of_three_or_type_one_two _ _ hr) xₛ yₛ d₁ d₂ σ N a (T₁ := T₁) (T₂ := T₂)

/-- Matching the original arithmetic action on the two specializations
gives a marked prime-residue isomorphism and its comparison modulo the
exponent. The residue action used for lifting is the abelianization of
the very same original specialization square. -/
theorem exists_primeFieldResidueIso_of_completedFrobenius
    (kₛ κ : Type) [Field kₛ] [Fintype kₛ] [CharP kₛ p] [Field κ] [Algebra kₛ κ]
    [IsAlgClosed κ] [IsAlgClosure kₛ κ] [IsSepClosure kₛ κ]
    (hcard : Nat.card kₛ = p)
    (ell : ℕ) (hell : ell.Prime) (hne : ell ≠ p) (hmem : ell ∈ sigma)
    (Φ : ArithmeticQuotient sigma (πX).ker ≃ₜ* ArithmeticQuotient sigma (πY).ker)
    (hΦ : ∀ z, arithmeticProjection sigma πY (Φ z) = arithmeticProjection sigma πX z)
    {C₁ V₁ C₂ V₂ : Scheme}
    [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral V₁] [IsNormalIntegral V₁]
    [IsLocallyNoetherian V₁] [CompactSpace V₁] [QuasiSeparatedSpace V₁]
    [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral V₂] [IsNormalIntegral V₂]
    [IsLocallyNoetherian V₂] [CompactSpace V₂] [QuasiSeparatedSpace V₂]
    (c₁ : C₁ ⟶ Spec (.of kₛ)) (c₂ : C₂ ⟶ Spec (.of kₛ))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [GeometricallyConnected c₂]
    (j₁ : V₁ ⟶ C₁) (j₂ : V₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
    (hr : 3 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ j₁))
    {Ωₛ Λₛ : Type} [Field Ωₛ] [Field Λₛ] [IsSepClosed Ωₛ] [IsSepClosed Λₛ]
    (xₛ : Spec (.of Ωₛ) ⟶ pullback (Spec.algebraMap kₛ κ) (j₁ ≫ c₁))
    (yₛ : Spec (.of Λₛ) ⟶ pullback (Spec.algebraMap kₛ κ) (j₂ ≫ c₂))
    (d₁ : π₁ᵉᵗ(xₛ) →ₜ* U₁) (d₂ : π₁ᵉᵗ(yₛ) →ₜ* U₂)
    (σ : Gal(K/k)) (N : ℕ) (a : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y)) :
    let β := Spec.algebraMap kₛ κ
    let b₁ := pullback.snd β (j₁ ≫ c₁)
    let b₂ := pullback.snd β (j₂ ≫ c₂)
    let P₁ := tameArithmeticProjection kₛ κ c₁ j₁ (xₛ ≫ b₁)
    let P₂ := tameArithmeticProjection kₛ κ c₂ j₂ (yₛ ≫ b₂)
    let φ := (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ)⁻¹
    ∀ (D₁ : OriginalCompletedFrobeniusComparison k K f x p sigma inertia P₁ σ φ
        (T := T₁) (U := U₁))
      (D₂ : OriginalCompletedFrobeniusComparison k K g y p sigma inertia P₂ σ φ
        (T := T₂) (U := U₂)),
    (∀ w, (D₁.geometricResidue (d₁ w) : π₁ᵗ(c₁, j₁, xₛ ≫ b₁)) =
      tameProjection c₁ j₁ (xₛ ≫ b₁) (fundamentalGroupHom b₁ xₛ w)) →
    (∀ w, (D₂.geometricResidue (d₂ w) : π₁ᵗ(c₂, j₂, yₛ ≫ b₂)) =
      tameProjection c₂ j₂ (yₛ ≫ b₂) (fundamentalGroupHom b₂ yₛ w)) →
    Function.Surjective D₂.specializeAbelian →
    D₂.action = (MixedAbelianProSigma.congr sigma a).toMulEquiv →
    (∀ z : TopologicalAbelianization (π₁ᵉᵗ(y)),
      let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization (π₁ᵉᵗ(y))) N).range
      Q (TopologicalAbelianization.congr a z) = Q z) →
    let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization P₂.ker) N).range
    ∃ (B : TopologicalAbelianization U₁ ≃ₜ* TopologicalAbelianization U₂)
      (I : C₁ ≅ C₂) (W : V₁ ≅ V₂) (hW : W.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁),
      j₁ ≫ I.hom = W.hom ≫ j₂ ∧ I.hom ≫ c₂ = c₁ ∧
      (∀ z, B (D₁.specializeAbelian z) =
        D₂.specializeAbelian (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z)) ∧
      let Wκ := coefficientBaseChangeSchemeIso β (j₁ ≫ c₁) (j₂ ≫ c₂) W hW
      ∀ (t : fiber (xₛ ≫ Wκ.hom) ≅ fiber yₛ) (z : TopologicalAbelianization (π₁ᵉᵗ(xₛ))),
        Q (TopologicalAbelianization.congr D₂.geometricResidue
            (TopologicalAbelianization.map d₂ (geometricAbelianMap xₛ yₛ Wκ.hom t z))) =
          Q (TopologicalAbelianization.congr D₂.geometricResidue
            (B (TopologicalAbelianization.map d₁ z))) := by
  exact exists_primeResidueIso_of_three_or_type_one_two
    k K f g x y p sigma inertia kₛ κ hcard ell hell hne hmem Φ hΦ
    c₁ c₂ j₁ j₂ (Or.inl hr) xₛ yₛ d₁ d₂ σ N a

/-- Matching the original arithmetic action on the two specializations
gives a marked prime-residue isomorphism and its comparison modulo the
exponent. The residue action used for lifting is the abelianization of
the very same original specialization square. -/
theorem exists_primeResidueIso_of_completedFrobenius
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (hover : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hdegree : v.asIdeal.inertiaDeg ℤ = 1)
    (kₛ κ : Type) [Field kₛ] [Fintype kₛ] [Field κ] [Algebra kₛ κ]
    [IsAlgClosed κ] [IsAlgClosure kₛ κ] [IsSepClosure kₛ κ]
    (e : IsLocalRing.ResidueField (v.valuation F).valuationSubring ≃+* kₛ)
    (ell : ℕ) (hell : ell.Prime) (hne : ell ≠ p) (hmem : ell ∈ sigma)
    (Φ : ArithmeticQuotient sigma (πX).ker ≃ₜ* ArithmeticQuotient sigma (πY).ker)
    (hΦ : ∀ z, arithmeticProjection sigma πY (Φ z) = arithmeticProjection sigma πX z)
    {C₁ V₁ C₂ V₂ : Scheme}
    [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral V₁] [IsNormalIntegral V₁]
    [IsLocallyNoetherian V₁] [CompactSpace V₁] [QuasiSeparatedSpace V₁]
    [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral V₂] [IsNormalIntegral V₂]
    [IsLocallyNoetherian V₂] [CompactSpace V₂] [QuasiSeparatedSpace V₂]
    (c₁ : C₁ ⟶ Spec (.of kₛ)) (c₂ : C₂ ⟶ Spec (.of kₛ))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [GeometricallyConnected c₂]
    (j₁ : V₁ ⟶ C₁) (j₂ : V₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
    (hr : 3 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ j₁))
    {Ωₛ Λₛ : Type} [Field Ωₛ] [Field Λₛ] [IsSepClosed Ωₛ] [IsSepClosed Λₛ]
    (xₛ : Spec (.of Ωₛ) ⟶ pullback (Spec.algebraMap kₛ κ) (j₁ ≫ c₁))
    (yₛ : Spec (.of Λₛ) ⟶ pullback (Spec.algebraMap kₛ κ) (j₂ ≫ c₂))
    (d₁ : π₁ᵉᵗ(xₛ) →ₜ* U₁) (d₂ : π₁ᵉᵗ(yₛ) →ₜ* U₂)
    (σ : Gal(K/k)) (N : ℕ) (a : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(y)) :
    let β := Spec.algebraMap kₛ κ
    let b₁ := pullback.snd β (j₁ ≫ c₁)
    let b₂ := pullback.snd β (j₂ ≫ c₂)
    let P₁ := tameArithmeticProjection kₛ κ c₁ j₁ (xₛ ≫ b₁)
    let P₂ := tameArithmeticProjection kₛ κ c₂ j₂ (yₛ ≫ b₂)
    let φ := (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ)⁻¹
    ∀ (D₁ : OriginalCompletedFrobeniusComparison k K f x p sigma inertia P₁ σ φ
        (T := T₁) (U := U₁))
      (D₂ : OriginalCompletedFrobeniusComparison k K g y p sigma inertia P₂ σ φ
        (T := T₂) (U := U₂)),
    (∀ w, (D₁.geometricResidue (d₁ w) : π₁ᵗ(c₁, j₁, xₛ ≫ b₁)) =
      tameProjection c₁ j₁ (xₛ ≫ b₁) (fundamentalGroupHom b₁ xₛ w)) →
    (∀ w, (D₂.geometricResidue (d₂ w) : π₁ᵗ(c₂, j₂, yₛ ≫ b₂)) =
      tameProjection c₂ j₂ (yₛ ≫ b₂) (fundamentalGroupHom b₂ yₛ w)) →
    Function.Surjective D₂.specializeAbelian →
    D₂.action = (MixedAbelianProSigma.congr sigma a).toMulEquiv →
    (∀ z : TopologicalAbelianization (π₁ᵉᵗ(y)),
      let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization (π₁ᵉᵗ(y))) N).range
      Q (TopologicalAbelianization.congr a z) = Q z) →
    let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization P₂.ker) N).range
    ∃ (B : TopologicalAbelianization U₁ ≃ₜ* TopologicalAbelianization U₂)
      (I : C₁ ≅ C₂) (W : V₁ ≅ V₂) (hW : W.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁),
      j₁ ≫ I.hom = W.hom ≫ j₂ ∧ I.hom ≫ c₂ = c₁ ∧
      (∀ z, B (D₁.specializeAbelian z) =
        D₂.specializeAbelian (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z)) ∧
      let Wκ := coefficientBaseChangeSchemeIso β (j₁ ≫ c₁) (j₂ ≫ c₂) W hW
      ∀ (t : fiber (xₛ ≫ Wκ.hom) ≅ fiber yₛ) (z : TopologicalAbelianization (π₁ᵉᵗ(xₛ))),
        Q (TopologicalAbelianization.congr D₂.geometricResidue
            (TopologicalAbelianization.map d₂ (geometricAbelianMap xₛ yₛ Wκ.hom t z))) =
          Q (TopologicalAbelianization.congr D₂.geometricResidue
            (B (TopologicalAbelianization.map d₁ z))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hcard, hchar, _⟩ := degreeOnePlace_primeResidue_reconstructionInputs
    F v p hp hover hdegree kₛ e ell hell hne sigma hmem
  let _ : CharP kₛ p := hchar
  exact exists_primeFieldResidueIso_of_completedFrobenius k K f g x y p sigma inertia
    kₛ κ hcard ell hell hne hmem Φ hΦ c₁ c₂ j₁ j₂ hr xₛ yₛ d₁ d₂ σ N a

end AnabelianGeometry.WeightFiltration
