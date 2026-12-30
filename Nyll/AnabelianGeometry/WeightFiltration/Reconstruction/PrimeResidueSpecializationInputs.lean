/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.PrimeFieldResidueComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldPrimeResidueModel
public import Nyll.AnabelianGeometry.FiniteField.PointSections.ArithmeticAbelianizationDisplacement
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # Actual prime-residue inputs for reconstructing the specialized open curves -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups.Generation ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open NumberField IsDedekindDomain
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

/-- The exact arithmetic label and characteristic at a degree-one place
supply the prime-to-characteristic input of prime-field reconstruction. -/
theorem degreeOnePlace_primeResidue_reconstructionInputs
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (hp : p.Prime)
    (hover : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hdegree : v.asIdeal.inertiaDeg ℤ = 1)
    (k : Type) [Field k]
    (e : IsLocalRing.ResidueField (v.valuation F).valuationSubring ≃+* k)
    (ell : ℕ) (hell : ell.Prime) (hne : ell ≠ p)
    (sigma : Set ℕ) (hmem : ell ∈ sigma) :
    Nat.card k = p ∧ CharP k p ∧ ∃ q ∈ sigma, q.Prime ∧ IsUnit (q : k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨f⟩ := residueField_originalValuation_equiv_zmod F p hp v hover hdegree
  let E := e.symm.trans f
  let _ : CharP k p := charP_of_injective_ringHom (f := E.symm.toRingHom) E.symm.injective p
  have hc : Nat.card k = p := (Nat.card_congr E.toEquiv).trans (Nat.card_zmod p)
  refine ⟨hc, inferInstance, ell, hmem, hell, (CharP.isUnit_natCast_iff hp).mpr ?_⟩
  exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hell).mp h).symm

/-- Repoint the actual tame projection onto the original geometric residue
open, retaining the value of every representative in the completed open. -/
theorem exists_residueTameMap_of_completedOpenIso
    {U V : Scheme} (I : U ≅ V) {Ω : Type} [Field Ω]
    (x : Spec (.of Ω) ⟶ U)
    {G H P : Type 1} {Γ : Type}
    [Group G] [Group H] [Group P] [Group Γ]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace P] [TopologicalSpace Γ]
    (π : P →ₜ* Γ)
    (q : π₁ᵉᵗ(x) →ₜ* G) (e : G ≃ₜ* π.ker)
    (a : π₁ᵉᵗ(x ≫ I.hom) →ₜ* H) (b : H →ₜ* P)
    (h : ∀ z, (e (q z) : P) = b (a (fundamentalGroupHom I.hom x z))) :
    ∃ d : π₁ᵉᵗ(x ≫ I.hom) →ₜ* G,
      (∀ z, d (fundamentalGroupHom I.hom x z) = q z) ∧
      ∀ w, (e (d w) : P) = b (a w) := by
  let E := pointedFundamentalGroupEquivOfIso I x (x ≫ I.hom) rfl
  let d := q.comp (ContinuousMonoidHom.ofClass E.symm)
  refine ⟨d, ?_, ?_⟩
  · intro z
    change q (E.symm (fundamentalGroupHom I.hom x z)) = q z
    have hz : E z = fundamentalGroupHom I.hom x z :=
      pointedFundamentalGroupEquivOfIso_apply I x (x ≫ I.hom) rfl z
    rw [← hz, E.symm_apply_apply]
  · intro w
    obtain ⟨z, rfl⟩ := E.surjective w
    have hz : E z = fundamentalGroupHom I.hom x z :=
      pointedFundamentalGroupEquivOfIso_apply I x (x ≫ I.hom) rfl z
    change (e (q (E.symm (E z))) : P) = b (a (E z))
    rw [E.symm_apply_apply, hz]
    exact h z

/-- The tame arithmetic projection at the actual closed geometric point
is surjective, as witnessed by the original étale representatives. -/
theorem residueTameArithmeticProjection_surjective
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    Function.Surjective (tameArithmeticProjection k κ c j x) := by
  intro σ
  obtain ⟨z, hz⟩ := arithmeticFundamentalGroupHom_surjective k κ (j ≫ c) x σ
  exact ⟨tameProjection c j x z, (tameArithmeticProjection_apply_projection k κ c j x z).trans hz⟩

/-- The residue Frobenius label at the actual completion produces all
residue arithmetic actions modulo the comparison exponent. -/
theorem residueAbelianPowerAction_of_actual_inverseFrobenius
    (k κ : Type) [Field k] [Fintype k] [Field κ] [Algebra k κ]
    [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
    {G H P : Type 1}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [CompactSpace P]
    (π : P →ₜ* Gal(κ/k)) [CompactSpace π.ker] (hπ : Function.Surjective π)
    (sigma : Set ℕ)
    (s : MixedAbelianProSigma.Quotient (G := G) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := H) sigma)
    (f : TopologicalAbelianization G →ₜ* TopologicalAbelianization H)
    (hf : Function.Surjective f) (e : H ≃ₜ* π.ker)
    (hAb : (TopologicalAbelianization.map s).comp
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp f)
    (d : G ≃ₜ* G) (z : ArithmeticQuotient sigma π.ker) (N : ℕ)
    (hLabel : arithmeticProjection sigma π z =
      (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)⁻¹) :
    let j := (MixedAbelianProSigma.congr sigma e).trans (arithmeticGeometricKernelEquiv sigma π)
    (∀ v, j (s (MixedAbelianProSigma.congr sigma d v)) = MulAut.conjNormal z (j (s v))) →
    let q₁ := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization G) N).range
    (∀ x, q₁ (TopologicalAbelianization.congr d x) = q₁ x) →
    let q₂ := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π.ker) N).range
    ∀ (g : P) (y : TopologicalAbelianization π.ker),
      q₂ (conjugationTopologicalAbelianizationContinuousAut π.ker g y) = q₂ y := by
  have hgen : TopologicallyGenerates ({arithmeticProjection sigma π z} : Set Gal(κ/k)) := by
    unfold TopologicallyGenerates
    rw [hLabel, Subgroup.closure_singleton_inv]
    exact AnabelianGeometry.FiniteField.finiteField_frobenius_topologicallyGenerates k κ
  exact residueAbelianPowerAction_trivial_of_mixedFrobenius π hπ sigma s f hf e hAb d z N hgen

/-- The actual residue reconstruction over a chosen prime field.
The same specialized representatives and Frobenius lift determine its
comparison on the full abelianizations modulo the chosen exponent. -/
theorem exists_primeResidueCurveIso_of_primeField_of_hyperbolic
    (p : ℕ) [Fact p.Prime]
    (k κ : Type) [Field k] [Fintype k] [CharP k p] [Field κ] [Algebra k κ]
    (hcard : Nat.card k = p)
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (ell : ℕ) (hell : ell.Prime) (hne : ell ≠ p)
    (sigma : Set ℕ) (hmem : ell ∈ sigma)
    {C₁ X₁ C₂ X₂ : Scheme}
    [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
    [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
    [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
    (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
    (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
    (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ + Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k κ c₁ j₁))
    (hExc : (SmoothProperCurve.geometricGenus k c₁,
      Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k κ c₁ j₁)) ≠ (1, 1))
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
    (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))
    {G H Gη : Type 1}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [Group Gη] [TopologicalSpace Gη] [IsTopologicalGroup Gη] [CompactSpace Gη]
    (d : π₁ᵉᵗ(x) →ₜ* G) (e : π₁ᵉᵗ(y) →ₜ* H) (N : ℕ) :
    let a₁ := pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
    let a₂ := pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)
    let P₁ := tameArithmeticProjection k κ c₁ j₁ (x ≫ a₁)
    let P₂ := tameArithmeticProjection k κ c₂ j₂ (y ≫ a₂)
    ∀ (i₁ : G ≃ₜ* P₁.ker) (i₂ : H ≃ₜ* P₂.ker),
      (∀ w, (i₁ (d w) : π₁ᵗ(c₁, j₁, x ≫ a₁)) =
        tameProjection c₁ j₁ (x ≫ a₁) (fundamentalGroupHom a₁ x w)) →
      (∀ w, (i₂ (e w) : π₁ᵗ(c₂, j₂, y ≫ a₂)) =
        tameProjection c₂ j₂ (y ≫ a₂) (fundamentalGroupHom a₂ y w)) →
    ∀ (R : ArithmeticQuotient sigma P₁.ker ≃ₜ* ArithmeticQuotient sigma P₂.ker)
      (_hR : ∀ a, arithmeticProjection sigma P₂ (R a) = arithmeticProjection sigma P₁ a)
      (V : MixedAbelianProSigma.Quotient (G := G) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (A : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H),
      (∀ z, TopologicalAbelianization.congr V
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) z) =
        TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (A z)) →
    let jG := (MixedAbelianProSigma.congr sigma i₁).trans (arithmeticGeometricKernelEquiv sigma P₁)
    let jH := (MixedAbelianProSigma.congr sigma i₂).trans (arithmeticGeometricKernelEquiv sigma P₂)
    (∀ z, R (jG z : ArithmeticQuotient sigma P₁.ker) = jH (V z)) →
    ∀ (sp : MixedAbelianProSigma.Quotient (G := Gη) sigma →ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (f : TopologicalAbelianization Gη →ₜ* TopologicalAbelianization H),
      Function.Surjective f →
      ((TopologicalAbelianization.map sp).comp
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp f) →
    ∀ (dη : Gη ≃ₜ* Gη) (w : ArithmeticQuotient sigma P₂.ker),
      arithmeticProjection sigma P₂ w = (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)⁻¹ →
      (∀ z, jH (sp (MixedAbelianProSigma.congr sigma dη z)) =
        MulAut.conjNormal w (jH (sp z))) →
      (∀ z : TopologicalAbelianization Gη,
        let q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization Gη) N).range
        q (TopologicalAbelianization.congr dη z) = q z) →
    let q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization P₂.ker) N).range
    ∃ (T : C₁ ≅ C₂) (F : X₁ ≅ X₂) (hF : F.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁),
      j₁ ≫ T.hom = F.hom ≫ j₂ ∧ T.hom ≫ c₂ = c₁ ∧
      let Fκ := coefficientBaseChangeSchemeIso (Spec.algebraMap k κ) (j₁ ≫ c₁) (j₂ ≫ c₂) F hF
      ∀ (t : fiber (x ≫ Fκ.hom) ≅ fiber y) (z : TopologicalAbelianization (π₁ᵉᵗ(x))),
        q (TopologicalAbelianization.congr i₂
            (TopologicalAbelianization.map e (geometricAbelianMap x y Fκ.hom t z))) =
          q (TopologicalAbelianization.congr i₂ (A (TopologicalAbelianization.map d z))) := by
  intro a₁ a₂ P₁ P₂ i₁ i₂ hi₁ hi₂ R hR V A hA jG jH hCompare sp f hf hAb dη w hLabel hAct hFix q
  have hp : p.Prime := Fact.out
  have hPrime : ∃ q ∈ sigma, q.Prime ∧ IsUnit (q : k) := by
    refine ⟨ell, hmem, hell, (CharP.isUnit_natCast_iff hp).mpr ?_⟩
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hell).mp h).symm
  have hSurj : Function.Surjective P₂ :=
    residueTameArithmeticProjection_surjective k κ c₂ j₂ (y ≫ a₂)
  have hTriv := residueAbelianPowerAction_of_actual_inverseFrobenius
    k κ P₂ hSurj sigma sp f hf i₂ hAb dη w N hLabel hAct hFix
  exact exists_primeField_specializedAbelianIso_of_hyperbolic
    k κ c₁ c₂ j₁ j₂ x y p hp hcard sigma hPrime hHyper hExc d e N
    i₁ i₂ hi₁ hi₂ R hR V A hA hCompare hTriv

/-- The comparison for three or more punctures or type (1,2). -/
theorem exists_primeResidueCurveIso_of_primeField_of_three_or_type_one_two
    (p : ℕ) [Fact p.Prime]
    (k κ : Type) [Field k] [Fintype k] [CharP k p] [Field κ] [Algebra k κ]
    (hcard : Nat.card k = p)
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (ell : ℕ) (hell : ell.Prime) (hne : ell ≠ p)
    (sigma : Set ℕ) (hmem : ell ∈ sigma)
    {C₁ X₁ C₂ X₂ : Scheme}
    [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
    [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
    [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
    (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
    (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
    (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
    (hr : 3 ≤ Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k κ c₁ j₁) ∨
      (SmoothProperCurve.geometricGenus k c₁,
        Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k κ c₁ j₁)) = (1, 2))
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
    (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))
    {G H Gη : Type 1}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [Group Gη] [TopologicalSpace Gη] [IsTopologicalGroup Gη] [CompactSpace Gη]
    (d : π₁ᵉᵗ(x) →ₜ* G) (e : π₁ᵉᵗ(y) →ₜ* H) (N : ℕ) :
    type_of% (exists_primeResidueCurveIso_of_primeField_of_hyperbolic
      p k κ hcard ell hell hne sigma hmem c₁ c₂ j₁ j₂
      (hyperbolic_of_three_or_type_one_two _ _ hr)
      (not_one_one_of_three_or_type_one_two _ _ hr) x y d e N (Gη := Gη)) :=
  exists_primeResidueCurveIso_of_primeField_of_hyperbolic
    p k κ hcard ell hell hne sigma hmem c₁ c₂ j₁ j₂
    (hyperbolic_of_three_or_type_one_two _ _ hr)
    (not_one_one_of_three_or_type_one_two _ _ hr) x y d e N (Gη := Gη)

/-- The actual residue reconstruction over a chosen prime field.
The same specialized representatives and Frobenius lift determine its
comparison on the full abelianizations modulo the chosen exponent. -/
theorem exists_primeResidueCurveIso_of_primeField
    (p : ℕ) [Fact p.Prime]
    (k κ : Type) [Field k] [Fintype k] [CharP k p] [Field κ] [Algebra k κ]
    (hcard : Nat.card k = p)
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (ell : ℕ) (hell : ell.Prime) (hne : ell ≠ p)
    (sigma : Set ℕ) (hmem : ell ∈ sigma)
    {C₁ X₁ C₂ X₂ : Scheme}
    [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
    [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
    [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
    (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
    (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
    (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
    (hr : 3 ≤ Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k κ c₁ j₁))
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
    (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))
    {G H Gη : Type 1}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [Group Gη] [TopologicalSpace Gη] [IsTopologicalGroup Gη] [CompactSpace Gη]
    (d : π₁ᵉᵗ(x) →ₜ* G) (e : π₁ᵉᵗ(y) →ₜ* H) (N : ℕ) :
    let a₁ := pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
    let a₂ := pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)
    let P₁ := tameArithmeticProjection k κ c₁ j₁ (x ≫ a₁)
    let P₂ := tameArithmeticProjection k κ c₂ j₂ (y ≫ a₂)
    ∀ (i₁ : G ≃ₜ* P₁.ker) (i₂ : H ≃ₜ* P₂.ker),
      (∀ w, (i₁ (d w) : π₁ᵗ(c₁, j₁, x ≫ a₁)) =
        tameProjection c₁ j₁ (x ≫ a₁) (fundamentalGroupHom a₁ x w)) →
      (∀ w, (i₂ (e w) : π₁ᵗ(c₂, j₂, y ≫ a₂)) =
        tameProjection c₂ j₂ (y ≫ a₂) (fundamentalGroupHom a₂ y w)) →
    ∀ (R : ArithmeticQuotient sigma P₁.ker ≃ₜ* ArithmeticQuotient sigma P₂.ker)
      (_hR : ∀ a, arithmeticProjection sigma P₂ (R a) = arithmeticProjection sigma P₁ a)
      (V : MixedAbelianProSigma.Quotient (G := G) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (A : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H),
      (∀ z, TopologicalAbelianization.congr V
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) z) =
        TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (A z)) →
    let jG := (MixedAbelianProSigma.congr sigma i₁).trans (arithmeticGeometricKernelEquiv sigma P₁)
    let jH := (MixedAbelianProSigma.congr sigma i₂).trans (arithmeticGeometricKernelEquiv sigma P₂)
    (∀ z, R (jG z : ArithmeticQuotient sigma P₁.ker) = jH (V z)) →
    ∀ (sp : MixedAbelianProSigma.Quotient (G := Gη) sigma →ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (f : TopologicalAbelianization Gη →ₜ* TopologicalAbelianization H),
      Function.Surjective f →
      ((TopologicalAbelianization.map sp).comp
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp f) →
    ∀ (dη : Gη ≃ₜ* Gη) (w : ArithmeticQuotient sigma P₂.ker),
      arithmeticProjection sigma P₂ w = (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)⁻¹ →
      (∀ z, jH (sp (MixedAbelianProSigma.congr sigma dη z)) =
        MulAut.conjNormal w (jH (sp z))) →
      (∀ z : TopologicalAbelianization Gη,
        let q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization Gη) N).range
        q (TopologicalAbelianization.congr dη z) = q z) →
    let q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization P₂.ker) N).range
    ∃ (T : C₁ ≅ C₂) (F : X₁ ≅ X₂) (hF : F.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁),
      j₁ ≫ T.hom = F.hom ≫ j₂ ∧ T.hom ≫ c₂ = c₁ ∧
      let Fκ := coefficientBaseChangeSchemeIso (Spec.algebraMap k κ) (j₁ ≫ c₁) (j₂ ≫ c₂) F hF
      ∀ (t : fiber (x ≫ Fκ.hom) ≅ fiber y) (z : TopologicalAbelianization (π₁ᵉᵗ(x))),
        q (TopologicalAbelianization.congr i₂
            (TopologicalAbelianization.map e (geometricAbelianMap x y Fκ.hom t z))) =
          q (TopologicalAbelianization.congr i₂ (A (TopologicalAbelianization.map d z))) := by
  exact exists_primeResidueCurveIso_of_primeField_of_three_or_type_one_two
    p k κ hcard ell hell hne sigma hmem c₁ c₂ j₁ j₂ (Or.inl hr) x y d e N

/-- The actual residue reconstruction at a chosen degree-one place.
The same specialized representatives and Frobenius lift determine its
comparison on the full abelianizations modulo the chosen exponent. -/
theorem exists_primeResidueCurveIso_at_degreeOnePlace
    (F₀ : Type) [Field F₀] [NumberField F₀] (v : HeightOneSpectrum (𝓞 F₀))
    (p : ℕ) [Fact p.Prime]
    (hover : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hdegree : v.asIdeal.inertiaDeg ℤ = 1)
    (k κ : Type) [Field k] [Fintype k] [Field κ] [Algebra k κ]
    (eResidue : IsLocalRing.ResidueField (v.valuation F₀).valuationSubring ≃+* k)
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (ell : ℕ) (hell : ell.Prime) (hne : ell ≠ p)
    (sigma : Set ℕ) (hmem : ell ∈ sigma)
    {C₁ X₁ C₂ X₂ : Scheme}
    [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
    [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
    [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
    (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
    (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
    (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
    (hr : 3 ≤ Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k κ c₁ j₁))
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
    (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))
    {G H Gη : Type 1}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [Group Gη] [TopologicalSpace Gη] [IsTopologicalGroup Gη] [CompactSpace Gη]
    (d : π₁ᵉᵗ(x) →ₜ* G) (e : π₁ᵉᵗ(y) →ₜ* H) (N : ℕ) :
    let a₁ := pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
    let a₂ := pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)
    let P₁ := tameArithmeticProjection k κ c₁ j₁ (x ≫ a₁)
    let P₂ := tameArithmeticProjection k κ c₂ j₂ (y ≫ a₂)
    ∀ (i₁ : G ≃ₜ* P₁.ker) (i₂ : H ≃ₜ* P₂.ker),
      (∀ w, (i₁ (d w) : π₁ᵗ(c₁, j₁, x ≫ a₁)) =
        tameProjection c₁ j₁ (x ≫ a₁) (fundamentalGroupHom a₁ x w)) →
      (∀ w, (i₂ (e w) : π₁ᵗ(c₂, j₂, y ≫ a₂)) =
        tameProjection c₂ j₂ (y ≫ a₂) (fundamentalGroupHom a₂ y w)) →
    ∀ (R : ArithmeticQuotient sigma P₁.ker ≃ₜ* ArithmeticQuotient sigma P₂.ker)
      (_hR : ∀ a, arithmeticProjection sigma P₂ (R a) = arithmeticProjection sigma P₁ a)
      (V : MixedAbelianProSigma.Quotient (G := G) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (A : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H),
      (∀ z, TopologicalAbelianization.congr V
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) z) =
        TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (A z)) →
    let jG := (MixedAbelianProSigma.congr sigma i₁).trans (arithmeticGeometricKernelEquiv sigma P₁)
    let jH := (MixedAbelianProSigma.congr sigma i₂).trans (arithmeticGeometricKernelEquiv sigma P₂)
    (∀ z, R (jG z : ArithmeticQuotient sigma P₁.ker) = jH (V z)) →
    ∀ (sp : MixedAbelianProSigma.Quotient (G := Gη) sigma →ₜ*
        MixedAbelianProSigma.Quotient (G := H) sigma)
      (f : TopologicalAbelianization Gη →ₜ* TopologicalAbelianization H),
      Function.Surjective f →
      ((TopologicalAbelianization.map sp).comp
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp f) →
    ∀ (dη : Gη ≃ₜ* Gη) (w : ArithmeticQuotient sigma P₂.ker),
      arithmeticProjection sigma P₂ w = (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)⁻¹ →
      (∀ z, jH (sp (MixedAbelianProSigma.congr sigma dη z)) =
        MulAut.conjNormal w (jH (sp z))) →
      (∀ z : TopologicalAbelianization Gη,
        let q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization Gη) N).range
        q (TopologicalAbelianization.congr dη z) = q z) →
    let q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization P₂.ker) N).range
    ∃ (T : C₁ ≅ C₂) (F : X₁ ≅ X₂) (hF : F.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁),
      j₁ ≫ T.hom = F.hom ≫ j₂ ∧ T.hom ≫ c₂ = c₁ ∧
      let Fκ := coefficientBaseChangeSchemeIso (Spec.algebraMap k κ) (j₁ ≫ c₁) (j₂ ≫ c₂) F hF
      ∀ (t : fiber (x ≫ Fκ.hom) ≅ fiber y) (z : TopologicalAbelianization (π₁ᵉᵗ(x))),
        q (TopologicalAbelianization.congr i₂
            (TopologicalAbelianization.map e (geometricAbelianMap x y Fκ.hom t z))) =
          q (TopologicalAbelianization.congr i₂ (A (TopologicalAbelianization.map d z))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hcard, hchar, _⟩ := degreeOnePlace_primeResidue_reconstructionInputs
    F₀ v p hp hover hdegree k eResidue ell hell hne sigma hmem
  let _ : CharP k p := hchar
  exact exists_primeResidueCurveIso_of_primeField p k κ hcard ell hell hne sigma hmem
    c₁ c₂ j₁ j₂ hr x y d e N

end AnabelianGeometry.WeightFiltration
