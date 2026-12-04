/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCyclotomicWeight
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimeToCharInertiaKernel
public import Nyll.AnabelianGeometry.WeightFiltration.LiteralArithmeticBoundaryWeight
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-!
# Intrinsic recognition of the actual abelian pro-ell compactification kernel

The original full integral weight theorem and the canonical primary retraction identify the
actual pro-ell compactification kernel with its intrinsic cyclotomic span. Thus arithmetic
equivariance on this coefficient quotient suffices; an isomorphism of the full geometric
abelianization is unnecessary. The rational compactification section remains the same
explicit input as in the existing full-weight theorem.
-/

public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace ProCGroups.Abelian.AbelianProPQuotient

universe u

/-- The actual pro-p kernel is the primary image of the full abelian kernel. -/
theorem ker_map_eq_primary_image
    (p : ℕ) [Fact p.Prime]
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f) :
    (map p f).toMonoidHom.ker =
      (TopologicalAbelianization.map f).toMonoidHom.ker.map
        (QuotientGroup.mk'
          (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))) := by
  rw [ker_map_of_surjective p f hf,
    TopologicalAbelianization.ker_map_of_surjective f hf, Subgroup.map_map]
  rfl

end ProCGroups.Abelian.AbelianProPQuotient

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open EtaleFundamentalGroups.Inertia NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

/-- The actual maximal abelian pro-ell compactification kernel is recognized
by the original arithmetic action over a finitely generated field of
characteristic zero. Only the compactification section is additionally supplied. -/
theorem literalArithmetic_primary_kernel_eq_openCyclotomicSpan
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C) [IsOpenImmersion i]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    [IsIntegral (Limits.pullback (specMap k κ) (i ≫ c))]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosure (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]
    (ε : SchemeHomOver (𝟙 (Spec (.of k))) c) (p : ℕ) [Fact p.Prime] :
    let X := Limits.pullback (specMap k κ) (i ≫ c)
    let J := coefficientModelMap (specMap k κ) c i
    let x := X.genericExtensionMorphism Ω
    (AbelianProPQuotient.map p (fundamentalGroupHom J x)).toMonoidHom.ker =
      openCyclotomicSpan
        (fun σ : κ ≃ₐ[k] κ => primeToRootsCoefficientMap κ κ σ.toRingHom)
        (fun σ z => residualQuotientContinuousMulEquiv
          (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut k κ U (i ≫ c) x σ) z) := by
  intro X J x
  let φ := specMap k κ
  let Cbar := Limits.pullback φ c
  let cbar : Cbar ⟶ Spec (.of κ) := Limits.pullback.fst φ c
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
  have : IsIntegral (Limits.pullback c φ) := isIntegral_pullback_Spec_field k c φ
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
  have hk := AbelianProPQuotient.ker_map_eq_primary_image p (fundamentalGroupHom J x) hf
  rw [hk]
  change ((compactificationAbelianizationMap J x).toMonoidHom.ker).map _ = _
  rw [literalArithmetic_compactification_kernel_eq_openCyclotomicSpan k κ c i ε]
  have : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(x)) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(x)) (Subgroup.isClosed_closedCommutator π₁ᵉᵗ(x))
  exact openCyclotomicSpan_map_primaryQuotient p (TopologicalAbelianization π₁ᵉᵗ(x))
    (fun σ : κ ≃ₐ[k] κ => primeToRootsCoefficientMap κ κ σ.toRingHom)
    (fun σ => geometricAbelianGaloisContinuousAut k κ U (i ≫ c) x σ)

end AnabelianGeometry.WeightFiltration
