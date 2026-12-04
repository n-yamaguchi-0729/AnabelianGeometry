module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryArithmeticWeight
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPRank
public import Nyll.AnabelianGeometry.WeightFiltration.TameMixedTypeRecovery
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison

/-! # Numerical invariants from the actual arithmetic primary weight -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits NeronModelInfra
open AnabelianGeometry.FiniteField
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u

private def quotientTargetEquiv
    {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [T2Space B]
    (f : A →ₜ* B) (hf : Function.Surjective f) : (A ⧸ f.toMonoidHom.ker) ≃ₜ* B := by
  let F := QuotientGroup.liftₜ f.toMonoidHom.ker f le_rfl
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 F.toMonoidHom F.continuous ⟨?_, ?_⟩
  · exact (QuotientGroup.injective_lift_iff f.toMonoidHom.ker f.toMonoidHom le_rfl).mpr rfl
  · intro y
    obtain ⟨x, hx⟩ := hf y
    exact ⟨QuotientGroup.mk' f.toMonoidHom.ker x, hx⟩

private theorem primary_map_surjective {A B : Type u} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [CompactSpace A] [CompactSpace B] (p : ℕ) [Fact p.Prime]
    (f : A →ₜ* B) (hf : Function.Surjective f) :
    Function.Surjective (AbelianProPQuotient.map p f) := by
  intro b
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p B b
  obtain ⟨v, rfl⟩ := hf x
  exact ⟨AbelianProPQuotient.mk p A v, rfl⟩

private theorem geometricPrimary_ranks
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    {C U : Scheme} [IsIntegral C] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C) [IsOpenImmersion i]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    [IsIntegral (pullback (specMap k κ) (i ≫ c))]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (specMap k κ) (i ≫ c))
    (p : ℕ) [Fact p.Prime] (hpκ : IsUnit (p : κ)) :
    let J := coefficientModelMap (specMap k κ) c i
    let g := geometricGenus k c
    let r := Nat.card (GeometricBoundaryPoint k κ c i)
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (π₁ᵉᵗ(x)))) = 2 * g + (r - 1) ∧
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (π₁ᵉᵗ(x ≫ J)))) = 2 * g := by
  intro J g r
  let b := specMap k κ
  let Y : Scheme := pullback b (i ≫ c)
  let Cbar : Scheme := pullback b c
  let cbar : Cbar ⟶ Spec (.of κ) := pullback.fst b c
  let C' : Scheme := pullback c b
  let c' : C' ⟶ Spec (.of κ) := pullback.snd c b
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  let : CompactSpace Y := inferInstance
  let : IsIntegral Cbar := IsIntegral.of_isIso (pullbackSymmetry c b).hom
  let : CompactSpace Cbar := QuasiCompact.compactSpace_of_compactSpace cbar
  let : Algebra κ Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let : Algebra κ C'.functionField := (baseToFunctionField c').toAlgebra
  let M := CurveModel.ofSmoothProperCurve cbar
  let : CompactSpace M.C := inferInstanceAs (CompactSpace Cbar)
  let : IsOpenImmersion (show Y ⟶ M.C from J) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback b c i).flip (inferInstance : IsOpenImmersion i)
  have hB : r = Nat.card (M.openBoundaryPlaces J) := Nat.card_congr
    (FiniteField.geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k κ c i)
  obtain ⟨E⟩ := AlgebraicCurve.nonempty_algEquiv_functionField_of_iso cbar c'
    (pullbackSymmetry b c) (pullbackSymmetry_hom_comp_snd b c)
  have hG : g = genusFF κ Cbar.functionField :=
    (geometricGenus_eq_genusFF_baseChange k c κ).trans (genusFF_eq_of_algEquiv E).symm
  have ho := GeometricFundamentalGroup.finrank_abelianProP_curve M J p hpκ x
  have hproper := GeometricFundamentalGroup.finrank_abelianProP_curve M (𝟙 M.C) p hpκ (x ≫ J)
  have hzero : Nat.card (M.openBoundaryPlaces (𝟙 M.C)) = 0 := by
    have h : M.openBoundaryPlaces (𝟙 M.C) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hv ⟨(M.placeEquiv.symm v).val, rfl⟩
    rw [h]
    exact Nat.card_of_isEmpty
  rw [← hG, ← hB] at ho
  rw [hzero, ← hG, Nat.zero_sub, Nat.add_zero] at hproper
  exact ⟨ho, hproper⟩

/-- A Galois-equivariant primary isomorphism preserves the actual primary
compactification kernel over a finitely generated field of characteristic zero. -/
theorem equivariantPrimary_compactificationKernel_of_sections
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme}
    [CompactSpace U₁] [QuasiSeparatedSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    [IsIntegral (pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsIntegral (pullback (specMap k κ) (i₂ ≫ c₂))]
    (ε₁ : SchemeHomOver (𝟙 (Spec (.of k))) c₁)
    (ε₂ : SchemeHomOver (𝟙 (Spec (.of k))) c₂)
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra (pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [Algebra (pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    [IsSepClosure (pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [IsSepClosure (pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    (p : ℕ) [Fact p.Prime] :
    let y₁ := (pullback (specMap k κ) (i₁ ≫ c₁)).genericExtensionMorphism Ω₁
    let y₂ := (pullback (specMap k κ) (i₂ ≫ c₂)).genericExtensionMorphism Ω₂
    ∀ (E : AbelianProPQuotient p (π₁ᵉᵗ(y₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y₂)))
      (_hE : ∀ s z,
        E (residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut k κ U₁ (i₁ ≫ c₁) y₁ s) z) =
        residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut k κ U₂ (i₂ ≫ c₂) y₂ s) (E z)),
      ((AbelianProPQuotient.map p
        (fundamentalGroupHom (coefficientModelMap (specMap k κ) c₁ i₁) y₁)).toMonoidHom.ker).map
          E.toMonoidHom =
        (AbelianProPQuotient.map p
          (fundamentalGroupHom (coefficientModelMap (specMap k κ) c₂ i₂) y₂)).toMonoidHom.ker := by
  intro y₁ y₂ E hE
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  rw [literalArithmetic_primary_kernel_eq_openCyclotomicSpan k κ c₁ i₁ ε₁ p,
    literalArithmetic_primary_kernel_eq_openCyclotomicSpan k κ c₂ i₂ ε₂ p]
  exact openCyclotomicSpan_map_equiv
    (fun s : κ ≃ₐ[k] κ => primeToRootsCoefficientMap κ κ s.toRingHom) _ _ E.toMulEquiv hE

/-- The actual primary isomorphism recovers the numerical invariants when
it carries the compactification kernels to one another. -/
theorem primary_geometricGenus_and_truncatedBoundary_of_mapped_kernel
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂]
    [CompactSpace U₁] [QuasiSeparatedSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    [IsIntegral (pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsIntegral (pullback (specMap k κ) (i₂ ≫ c₂))]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (y₁ : Spec (.of Ω₁) ⟶ pullback (specMap k κ) (i₁ ≫ c₁))
    (y₂ : Spec (.of Ω₂) ⟶ pullback (specMap k κ) (i₂ ≫ c₂))
    (p : ℕ) [Fact p.Prime] (hpκ : IsUnit (p : κ))
    (E : AbelianProPQuotient p (π₁ᵉᵗ(y₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y₂)))
    (hker : ((AbelianProPQuotient.map p
      (fundamentalGroupHom (coefficientModelMap (specMap k κ) c₁ i₁) y₁)).toMonoidHom.ker).map
        E.toMonoidHom = (AbelianProPQuotient.map p
          (fundamentalGroupHom (coefficientModelMap (specMap k κ) c₂ i₂) y₂)).toMonoidHom.ker) :
    geometricGenus k c₁ = geometricGenus k c₂ ∧
      Nat.card (GeometricBoundaryPoint k κ c₁ i₁) - 1 =
        Nat.card (GeometricBoundaryPoint k κ c₂ i₂) - 1 := by
  let b := specMap k κ
  let J₁ := coefficientModelMap b c₁ i₁
  let J₂ := coefficientModelMap b c₂ i₂
  let f₁ := AbelianProPQuotient.map p (fundamentalGroupHom J₁ y₁)
  let f₂ := AbelianProPQuotient.map p (fundamentalGroupHom J₂ y₂)
  let : IsOpenImmersion J₁ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from @IsOpenImmersion))
    (coefficientBaseChange_isPullback b c₁ i₁).flip (inferInstance : IsOpenImmersion i₁)
  let : IsOpenImmersion J₂ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from @IsOpenImmersion))
    (coefficientBaseChange_isPullback b c₂ i₂).flip (inferInstance : IsOpenImmersion i₂)
  let : IsIntegral (pullback b c₁ : Scheme) := IsIntegral.of_isIso (pullbackSymmetry c₁ b).hom
  let : IsIntegral (pullback b c₂ : Scheme) := IsIntegral.of_isIso (pullbackSymmetry c₂ b).hom
  let cbar₁ := pullback.fst b c₁
  let cbar₂ := pullback.fst b c₂
  let : IsLocallyNoetherian (pullback b c₁ : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian cbar₁
  let : IsLocallyNoetherian (pullback b c₂ : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian cbar₂
  let : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  let : IsNormalIntegral (pullback b c₁ : Scheme) := IsNormalIntegral.of_stalks _
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk cbar₁ z).2)
  let : IsNormalIntegral (pullback b c₂ : Scheme) := IsNormalIntegral.of_stalks _
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk cbar₂ z).2)
  have hf₁ := primary_map_surjective p (fundamentalGroupHom J₁ y₁)
    (fundamentalGroupHom_surjective_of_isOpenImmersion J₁ y₁)
  have hf₂ := primary_map_surjective p (fundamentalGroupHom J₂ y₂)
    (fundamentalGroupHom_surjective_of_isOpenImmersion J₂ y₂)
  let C := QuotientGroup.congrₜ f₁.toMonoidHom.ker f₂.toMonoidHom.ker E hker
  let G := (quotientTargetEquiv f₁ hf₁).symm.trans (C.trans (quotientTargetEquiv f₂ hf₂))
  have hOpen := primaryEquiv_finrank p E
  have hProper := primaryEquiv_finrank p G
  obtain ⟨hO₁, hP₁⟩ := geometricPrimary_ranks k κ c₁ i₁ y₁ p hpκ
  obtain ⟨hO₂, hP₂⟩ := geometricPrimary_ranks k κ c₂ i₂ y₂ p hpκ
  change Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (π₁ᵉᵗ(y₁ ≫ J₁)))) =
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (π₁ᵉᵗ(y₂ ≫ J₂)))) at hProper
  rw [hP₁, hP₂] at hProper
  rw [hO₁, hO₂] at hOpen
  omega

/-- An equivariant primary isomorphism preserves the genus and truncated
boundary count. The characteristic-zero weight recognition uses the chosen
sections, and the ranks are computed on the actual geometric groups. -/
theorem equivariantPrimary_geometricGenus_and_truncatedBoundary_of_sections
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂]
    [CompactSpace U₁] [QuasiSeparatedSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    [IsIntegral (pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsIntegral (pullback (specMap k κ) (i₂ ≫ c₂))]
    (ε₁ : SchemeHomOver (𝟙 (Spec (.of k))) c₁)
    (ε₂ : SchemeHomOver (𝟙 (Spec (.of k))) c₂)
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra (pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [Algebra (pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    [IsSepClosure (pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [IsSepClosure (pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    (p : ℕ) [Fact p.Prime] :
    let y₁ := (pullback (specMap k κ) (i₁ ≫ c₁)).genericExtensionMorphism Ω₁
    let y₂ := (pullback (specMap k κ) (i₂ ≫ c₂)).genericExtensionMorphism Ω₂
    ∀ (E : AbelianProPQuotient p (π₁ᵉᵗ(y₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y₂)))
      (_hE : ∀ s z,
        E (residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut k κ U₁ (i₁ ≫ c₁) y₁ s) z) =
        residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut k κ U₂ (i₂ ≫ c₂) y₂ s) (E z)),
      geometricGenus k c₁ = geometricGenus k c₂ ∧
        Nat.card (GeometricBoundaryPoint k κ c₁ i₁) - 1 =
          Nat.card (GeometricBoundaryPoint k κ c₂ i₂) - 1 := by
  intro y₁ y₂ E hE
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have hpκ : IsUnit (p : κ) := isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact primary_geometricGenus_and_truncatedBoundary_of_mapped_kernel
    k κ c₁ c₂ i₁ i₂ y₁ y₂ p hpκ E
    (equivariantPrimary_compactificationKernel_of_sections k κ c₁ c₂ i₁ i₂ ε₁ ε₂ p E hE)

end AnabelianGeometry.WeightFiltration
