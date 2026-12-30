/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.SectionCoverCharacters
public import Nyll.ProCGroups.Abelian.FirstCoverFrobeniusTransport
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Actual section-cover H¹ under a marked Sigma isomorphism

The target section and its covering neighborhood are constructed from the
intrinsic first quotient. The actual rational H¹ groups of the corresponding
finite étale covers are Frobenius-equivariantly isomorphic. Their arithmetic
fundamental groups are not assumed isomorphic: the comparison factors through
the original geometric character modules and the given mixed quotient map.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale EtaleCohomology.Classical ProCGroups.Abelian
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology)
open ProCGroups.Abelian.MixedAbelianProSigma
open scoped TensorProduct

namespace EtaleFundamentalGroups.Cohomology

private theorem equivariant_comparison
    {R A B C D : Type*} [Field R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (EX : A ≃ₗ[R] C) (EY : B ≃ₗ[R] D) (E : D ≃ₗ[R] C)
    (FX : Module.End R A) (FY : Module.End R B)
    {GX : Module.End R C} {GY : Module.End R D}
    (hE : E.toLinearMap.comp GY = GX.comp E.toLinearMap)
    (hX : ∀ a, EX (FX a) = GX (EX a)) (hY : ∀ b, EY (FY b) = GY (EY b)) :
    ∃ F : B ≃ₗ[R] A, ∀ b, F (FY b) = FX (F b) := by
  refine ⟨EY.trans (E.trans EX.symm), ?_⟩
  intro b
  apply EX.injective
  rw [hX]
  simp only [LinearEquiv.trans_apply, EX.apply_symm_apply, hY]
  exact LinearMap.congr_fun hE (EY b)

section Characters

variable {P P' : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [CompactSpace P] [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
  [T2Space P'] [CompactSpace P'] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The character description of a Frobenius operator, with the choice of lift retained. -/
private def hasCharacterLift (ℓ : ℕ) [Fact ℓ.Prime] (γ : Γ) (π : P →ₜ* Γ)
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] (Φ : Module.End ℚ_[ℓ] V) : Prop :=
  let G := firstCoverGeometricSubgroup π.toMonoidHom.ker H
  let _moduleG := padicCharacterModule ℓ G
  let W := TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ]))
  ∃ E : V ≃ₗ[ℚ_[ℓ]] W, ∃ (g : P) (hg : arithmeticFirstMk π.toMonoidHom.ker g ∈ H),
    π g = γ ∧ ∀ a, E (Φ a) =
      ((padicCharacterPullback ℓ
        (originalFirstCoverConjugation π.toMonoidHom.ker H g hg)).baseChange ℚ_[ℓ]) (E a)

private theorem compare_character_lifts (sigma : Set ℕ) (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
    (e : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ* ArithmeticQuotient sigma π'.toMonoidHom.ker)
    (he : ∀ g, arithmeticProjection sigma π' (e g) = arithmeticProjection sigma π g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ∈ sigma)
    (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker)) (γ : Γ)
    {A B : Type*} [AddCommGroup A] [Module ℚ_[ℓ] A] [AddCommGroup B] [Module ℚ_[ℓ] B]
    (ΦX : Module.End ℚ_[ℓ] A) (ΦY : Module.End ℚ_[ℓ] B)
    (hX : hasCharacterLift ℓ γ π H ΦX)
    (hY : hasCharacterLift ℓ γ π' (transportFirstOpenSubgroup sigma π π' e he H) ΦY) :
    ∃ E : B ≃ₗ[ℚ_[ℓ]] A, ∀ a, E (ΦY a) = ΦX (E a) := by
  unfold hasCharacterLift at hX hY
  obtain ⟨EX, gX, hgX, hπX, hFX⟩ := hX
  obtain ⟨EY, gY, hgY, hπY, hFY⟩ := hY
  let HY := transportFirstOpenSubgroup sigma π π' e he H
  let _moduleX := padicCharacterModule ℓ (firstCoverGeometricSubgroup π.toMonoidHom.ker H)
  let _moduleY := padicCharacterModule ℓ (firstCoverGeometricSubgroup π'.toMonoidHom.ker HY)
  let C := (firstCoverPadicCharacterEquivOfMarked sigma π π' e he ℓ hℓ H).baseChange
    ℤ_[ℓ] ℚ_[ℓ] _ _
  have hC := firstCoverRationalCharacterEquivOfMarked_conjugation
    sigma π π' e he ℓ hℓ H gX gY hgX hgY (hπY.trans hπX.symm)
  exact equivariant_comparison EX EY C ΦX ΦY hC hFX hFY

end Characters

variable (k L : Type u) [Field k] [Fintype k] [Field L]
  [Algebra k L] [IsSepClosure k L]
  {X Y : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
  {ΩX ΩY : Type u} [Field ΩX] [Field ΩY] [IsSepClosed ΩX] [IsSepClosed ΩY]
  [Algebra X.functionField ΩX] [IsSepClosure X.functionField ΩX]
  [Algebra Y.functionField ΩY] [IsSepClosure Y.functionField ΩY]
  [Algebra k ΩX] [Algebra L ΩX] [IsScalarTower k L ΩX]
  [Algebra k ΩY] [Algebra L ΩY] [IsScalarTower k L ΩY]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) fX)]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) fY)]
  (xiX : Spec (.of ΩX) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) fX)
  (xiY : Spec (.of ΩY) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) fY)

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))

/-- Express the section-cover computation in the character space for a single scheme. -/
private theorem sectionCover_characterLift
    (hX : xiX ≫ Limits.pullback.snd b fX = X.genericExtensionMorphism ΩX)
    (hL : xiX ≫ Limits.pullback.fst b fX =
      Spec.map (CommRingCat.ofHom (algebraMap L ΩX)))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let π := arithmeticFundamentalGroupHom k L fX (xiX ≫ Limits.pullback.snd b fX)
    ∀ (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
      (s : (L ≃ₐ[k] L) →* ArithmeticFirstQuotient π.toMonoidHom.ker),
      (∀ γ, arithmeticFirstProjection π (s γ) = γ) → s.range ≤ H.toSubgroup →
      let A := openSubgroupCover (fiber (xiX ≫ Limits.pullback.snd b fX))
        (firstCoverArithmeticSubgroup π.toMonoidHom.ker H)
      let _overA : A.left.Over (Spec (.of k)) := ⟨A.hom ≫ fX⟩
      let V := rationalEllAdicCohomology ℓ (Limits.pullback (A.left ↘ Spec (.of k)) b) 1
      let Φ : Module.End ℚ_[ℓ] V := finiteFieldFrobeniusRationalEllAdicCohomology k L A.left ℓ 1
      hasCharacterLift ℓ (FiniteField.frobeniusAlgEquivOfAlgebraic k L) π H Φ := by
  intro π H s hs hH A _overA V Φ
  exact exists_firstSectionCover_characterFrobenius k L fX xiX hX hL ℓ H s hs hH

/-- A marked mixed-quotient isomorphism supplies an actual Frobenius-equivariant
H¹ comparison for every first-section neighborhood and its transported cover. -/
theorem exists_markedSectionCover_frobeniusEquiv
    (hXX : xiX ≫ Limits.pullback.snd b fX = X.genericExtensionMorphism ΩX)
    (hXL : xiX ≫ Limits.pullback.fst b fX =
      Spec.map (CommRingCat.ofHom (algebraMap L ΩX)))
    (hYX : xiY ≫ Limits.pullback.snd b fY = Y.genericExtensionMorphism ΩY)
    (hYL : xiY ≫ Limits.pullback.fst b fY =
      Spec.map (CommRingCat.ofHom (algebraMap L ΩY)))
    (sigma : Set ℕ) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ∈ sigma) :
    let πX := arithmeticFundamentalGroupHom k L fX (xiX ≫ Limits.pullback.snd b fX)
    let πY := arithmeticFundamentalGroupHom k L fY (xiY ≫ Limits.pullback.snd b fY)
    let _compactKerX : CompactSpace πX.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πX
    let _compactKerY : CompactSpace πY.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πY
    ∀ (e : ArithmeticQuotient sigma πX.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πY.toMonoidHom.ker)
      (he : ∀ g, arithmeticProjection sigma πY (e g) = arithmeticProjection sigma πX g)
      (s : (L ≃ₐ[k] L) →* ArithmeticFirstQuotient πX.toMonoidHom.ker)
      (_hs : ∀ γ, arithmeticFirstProjection πX (s γ) = γ)
      (H : OpenSubgroup (ArithmeticFirstQuotient πX.toMonoidHom.ker))
      (_hH : s.range ≤ H.toSubgroup),
      let HY := transportFirstOpenSubgroup sigma πX πY e he H
      let AX := openSubgroupCover (fiber (xiX ≫ Limits.pullback.snd b fX))
        (firstCoverArithmeticSubgroup πX.toMonoidHom.ker H)
      let AY := openSubgroupCover (fiber (xiY ≫ Limits.pullback.snd b fY))
        (firstCoverArithmeticSubgroup πY.toMonoidHom.ker HY)
      let _overAX : AX.left.Over (Spec (.of k)) := ⟨AX.hom ≫ fX⟩
      let _overAY : AY.left.Over (Spec (.of k)) := ⟨AY.hom ≫ fY⟩
      let VX := rationalEllAdicCohomology ℓ (Limits.pullback (AX.left ↘ Spec (.of k)) b) 1
      let VY := rationalEllAdicCohomology ℓ (Limits.pullback (AY.left ↘ Spec (.of k)) b) 1
      let ΦX : Module.End ℚ_[ℓ] VX := finiteFieldFrobeniusRationalEllAdicCohomology k L AX.left ℓ 1
      let ΦY : Module.End ℚ_[ℓ] VY := finiteFieldFrobeniusRationalEllAdicCohomology k L AY.left ℓ 1
      ∃ E : VY ≃ₗ[ℚ_[ℓ]] VX, ∀ a : VY, E (ΦY a) = ΦX (E a) := by
  intro πX πY _compactKerX _compactKerY e he s hs H hH HY AX AY _overAX _overAY
    VX VY ΦX ΦY
  let e₁ := firstEquivOfMarked sigma πX πY e he
  let sY := e₁.toMulEquiv.toMonoidHom.comp s
  have hsY (γ : L ≃ₐ[k] L) : arithmeticFirstProjection πY (sY γ) = γ :=
    (firstEquivOfMarked_over_base sigma πX πY e he (s γ)).trans (hs γ)
  have hHY : sY.range ≤ HY.toSubgroup := by
    rintro z ⟨γ, rfl⟩
    exact (congrArg (fun x => x ∈ H) (e₁.symm_apply_apply (s γ))).mpr (hH ⟨γ, rfl⟩)
  refine compare_character_lifts sigma πX πY e he ℓ hℓ H
    (FiniteField.frobeniusAlgEquivOfAlgebraic k L) ΦX ΦY ?_ ?_
  · exact sectionCover_characterLift k L fX xiX hXX hXL ℓ H s hs hH
  · exact sectionCover_characterLift k L fY xiY hYX hYL ℓ HY sY hsY hHY

end EtaleFundamentalGroups.Cohomology
