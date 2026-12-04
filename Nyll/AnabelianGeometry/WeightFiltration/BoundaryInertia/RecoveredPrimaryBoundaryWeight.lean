/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RetainedPrimaryWeight
public import Nyll.AnabelianGeometry.WeightFiltration.RecoveredArithmeticBoundaryWeight

/-!
# Actual primary weight on the recovered geometric compactification

The original open immersion is surjective on fundamental groups. The proved full weight
equality at the actual recovered point therefore gives the exact primary compactification
kernel, through the canonical primary retraction. No replacement point or action is
introduced.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open EtaleFundamentalGroups.Inertia NeronModelInfra ProCGroups ProCGroups.ProC
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- At any actual geometric point of the recovered open curve, full integral
weight implies the exact primary kernel for the same original action. -/
theorem recovered_primary_kernel_of_full_weight
    (E κ : Type) [Field E] [Field κ] [IsAlgClosed κ]
    [Algebra E κ] [IsSepClosure E κ]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of E)) (i : U ⟶ C) [IsOpenImmersion i]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    [IsIntegral (Limits.pullback (specMap E κ) (i ≫ c))]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Limits.pullback (specMap E κ) (i ≫ c))
    (p : ℕ) [Fact p.Prime]
    (hweight : (compactificationAbelianizationMap
        (coefficientModelMap (specMap E κ) c i) x).toMonoidHom.ker =
      openCyclotomicSpan
        (fun σ : Gal(κ/E) => primeToRootsCoefficientMap κ κ σ.toRingHom)
        (fun σ => geometricAbelianGaloisAction E κ U (i ≫ c) x σ)) :
    (AbelianProPQuotient.map p
      (fundamentalGroupHom (coefficientModelMap (specMap E κ) c i) x)).toMonoidHom.ker =
      openCyclotomicSpan
        (fun σ : Gal(κ/E) => primeToRootsCoefficientMap κ κ σ.toRingHom)
        (fun σ z => residualQuotientContinuousMulEquiv
          (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut E κ U (i ≫ c) x σ) z) := by
  let φ := specMap E κ
  let Cbar := Limits.pullback φ c
  let cbar : Cbar ⟶ Spec (.of κ) := Limits.pullback.fst φ c
  let J := coefficientModelMap φ c i
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
  have : IsIntegral (Limits.pullback c φ) := isIntegral_pullback_Spec_field E c φ
  have : IsIntegral Cbar := IsIntegral.of_isIso (Limits.pullbackSymmetry c φ).hom
  have : Smooth cbar := inferInstance
  have : IsLocallyNoetherian Cbar := LocallyOfFiniteType.isLocallyNoetherian cbar
  have : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral Cbar := IsNormalIntegral.of_stalks Cbar
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk cbar z).2)
  have : IsOpenImmersion J := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from @IsOpenImmersion))
    (coefficientBaseChange_isPullback φ c i).flip (inferInstance : IsOpenImmersion i)
  have hf := fundamentalGroupHom_surjective_of_isOpenImmersion J x
  exact primary_kernel_eq_openCyclotomicSpan_of_full_kernel p
    (fundamentalGroupHom J x) hf
    (fun σ : Gal(κ/E) => primeToRootsCoefficientMap κ κ σ.toRingHom)
    (fun σ => geometricAbelianGaloisContinuousAut E κ U (i ≫ c) x σ) hweight

/-- The existing recovered full-weight theorem supplies the primary equality
at the literal recovered point over the same finitely generated coefficient field. -/
theorem recoveredArithmetic_primary_kernel_eq_openCyclotomicSpan
    (E κ : Type) [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra E κ] [IsSepClosure E κ]
    {C U W : Scheme} [CompactSpace U] [QuasiSeparatedSpace U] [IsIntegral W]
    (c : C ⟶ Spec (.of E)) (i : U ⟶ C) [IsOpenImmersion i]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (R : Limits.pullback (specMap E κ) (i ≫ c) ≅ W)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra W.functionField Ω] [IsSepClosure W.functionField Ω]
    (ε : SchemeHomOver (𝟙 (Spec (.of E))) c) (p : ℕ) [Fact p.Prime] :
    letI : IsIntegral (Limits.pullback (specMap E κ) (i ≫ c)) := IsIntegral.of_isIso R.inv
    let x := W.genericExtensionMorphism Ω ≫ R.inv
    (AbelianProPQuotient.map p
      (fundamentalGroupHom (coefficientModelMap (specMap E κ) c i) x)).toMonoidHom.ker =
      openCyclotomicSpan
        (fun σ : Gal(κ/E) => primeToRootsCoefficientMap κ κ σ.toRingHom)
        (fun σ z => residualQuotientContinuousMulEquiv
          (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut E κ U (i ≫ c) x σ) z) := by
  let : IsIntegral (Limits.pullback (specMap E κ) (i ≫ c)) := IsIntegral.of_isIso R.inv
  exact recovered_primary_kernel_of_full_weight E κ c i
    (W.genericExtensionMorphism Ω ≫ R.inv) p
    (recoveredArithmetic_compactification_kernel_eq_openCyclotomicSpan E κ c i R ε)

end AnabelianGeometry.WeightFiltration
