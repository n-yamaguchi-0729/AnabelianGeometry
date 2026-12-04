module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryArithmeticWeight
public import Nyll.AnabelianGeometry.WeightFiltration.TameCurveWeightRank

/-!
# The intrinsic weight in the actual tame compactification kernel

The canonical etale-to-tame quotient comparison transports the original geometric arithmetic
action. The resulting intrinsic span is exactly the kernel of the linear map used in
`TameCurveWeightRank`, with the same original representatives and the same canonical p-adic
module structures. The characteristic-zero statement retains the compactification section of
the original integral weight theorem. The integral geometric pullback is a standard
consequence of geometric integrality, not a weight hypothesis.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open EtaleFundamentalGroups.Tame EtaleFundamentalGroups.Inertia NeronModelInfra

namespace EtaleFundamentalGroups.Tame

universe u

/-- The additive and multiplicative canonical tame comparisons have the
same inverse on every original pro-p element. -/
theorem tameAbelianProPLinearEquiv_symm_toMul
    {K : Type u} [Field K] {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
    (c : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j] (p : ℕ) [Fact p.Prime]
    (hp : IsUnit (p : K)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X)
    (z : Additive (AbelianProPQuotient p (π₁ᵗ(c, j, x)))) :
    ((tameAbelianProPLinearEquiv c j p hp x).symm z).toMul =
      (tameAbelianProPEquivOfIsUnit c j p hp x).symm z.toMul := by
  let E := tameAbelianProPEquivOfIsUnit c j p hp x
  let L := tameAbelianProPLinearEquiv c j p hp x
  apply E.injective
  rw [E.apply_symm_apply]
  change (L (L.symm z)).toMul = z.toMul
  rw [L.apply_symm_apply]

end EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

/-- The literal coefficient extension of an open immersion is an open immersion. -/
theorem literalCoefficientOpen_isOpenImmersion
    {T T' C U : Scheme} (φ : T' ⟶ T) (c : C ⟶ T)
    (i : U ⟶ C) [IsOpenImmersion i] :
    IsOpenImmersion (coefficientModelMap φ c i) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from @IsOpenImmersion))
    (coefficientBaseChange_isPullback φ c i).flip (inferInstance : IsOpenImmersion i)

attribute [local instance] literalCoefficientOpen_isOpenImmersion

/-- The intrinsic span for the arithmetic action transported through the
original tame comparison is precisely the actual linear compactification
kernel. This is the map used in the geometric type-rank theorem. -/
theorem literalArithmetic_tame_primary_mem_kernel_iff
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C) [IsOpenImmersion i]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    [IsIntegral (Limits.pullback (specMap k κ) c)]
    [IsIntegral (Limits.pullback (specMap k κ) (i ≫ c))]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosure (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]
    (ε : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : κ)) :
    let X := Limits.pullback (specMap k κ) (i ≫ c)
    let J := coefficientModelMap (specMap k κ) c i
    let cbar := Limits.pullback.fst (specMap k κ) c
    let x := X.genericExtensionMorphism Ω
    let E := tameAbelianProPEquivOfIsUnit cbar J p hp x
    let EL := tameAbelianProPLinearEquiv cbar J p hp x
    let L := (AbelianProPQuotient.mapLinear p (π₁ᵉᵗ(x)) (fundamentalGroupHom J x)).comp
      EL.symm.toLinearMap
    ∀ z : Additive (AbelianProPQuotient p (π₁ᵗ(cbar, J, x))),
      z ∈ L.ker ↔ z.toMul ∈ openCyclotomicSpan
        (fun σ : κ ≃ₐ[k] κ => primeToRootsCoefficientMap κ κ σ.toRingHom)
        (fun σ y => E (residualQuotientContinuousMulEquiv
          (FiniteGroupClass.pGroup_hereditary p)
          (geometricAbelianGaloisContinuousAut k κ U (i ≫ c) x σ) (E.symm y))) := by
  intro X J cbar x E EL L z
  let a := fun σ : κ ≃ₐ[k] κ => primeToRootsCoefficientMap κ κ σ.toRingHom
  let ρ := fun σ => residualQuotientContinuousMulEquiv
    (FiniteGroupClass.pGroup_hereditary p)
    (geometricAbelianGaloisContinuousAut k κ U (i ≫ c) x σ)
  let ρt := fun σ y => E (ρ σ (E.symm y))
  have hspan : (openCyclotomicSpan a (fun σ y => ρ σ y)).map E.toMonoidHom =
      openCyclotomicSpan a ρt := by
    apply openCyclotomicSpan_map_equiv a (fun σ y => ρ σ y) ρt E.toMulEquiv
    intro σ y
    change E (ρ σ y) = E (ρ σ (E.symm (E y)))
    rw [E.symm_apply_apply]
  have hweight := literalArithmetic_primary_kernel_eq_openCyclotomicSpan k κ c i (Ω := Ω) ε p
  change (AbelianProPQuotient.map p (fundamentalGroupHom J x)).toMonoidHom.ker =
    openCyclotomicSpan a (fun σ y => ρ σ y) at hweight
  have hker : z ∈ L.ker ↔ E.symm z.toMul ∈
      (AbelianProPQuotient.map p (fundamentalGroupHom J x)).toMonoidHom.ker := by
    change (AbelianProPQuotient.map p (fundamentalGroupHom J x))
      ((EL.symm z).toMul) = 1 ↔ _
    rw [tameAbelianProPLinearEquiv_symm_toMul cbar J p hp x z]
    rfl
  rw [hker, hweight]
  change E.symm z.toMul ∈ openCyclotomicSpan a (fun σ y => ρ σ y) ↔
    z.toMul ∈ openCyclotomicSpan a ρt
  rw [← hspan]
  constructor
  · intro hz
    exact ⟨E.symm z.toMul, hz, E.apply_symm_apply z.toMul⟩
  · rintro ⟨y, hy, h⟩
    change E y = z.toMul at h
    have hyz : y = E.symm z.toMul := by
      apply E.injective
      rw [h, E.apply_symm_apply]
    exact hyz ▸ hy

end AnabelianGeometry.WeightFiltration
