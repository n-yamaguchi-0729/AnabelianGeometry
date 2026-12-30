module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.FiniteFieldGeometricPrimaryWeight
public import Nyll.GaloisCohomology.FieldTheory.PerfectFinitelyGenerated
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationSquare
public import Nyll.AnabelianGeometry.WeightFiltration.SectionFreePrimaryArithmeticWeight

/-! # Primary weights of matched geometric model curves over finite constant extensions -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- Replacing the target of the actual compactification map by an isomorphic
compactification preserves its primary kernel at the same geometric point. -/
theorem primaryCompactificationKernel_eq_of_postcomp_iso
    {X C D : Scheme} (j : X ⟶ C) (e : C ≅ D)
    {Ω : Type} [Field Ω] (y : Spec (.of Ω) ⟶ X) (p : ℕ) [Fact p.Prime] :
    (AbelianProPQuotient.map p (fundamentalGroupHom (j ≫ e.hom) y)).toMonoidHom.ker =
      (AbelianProPQuotient.map p (fundamentalGroupHom j y)).toMonoidHom.ker := by
  let z := y ≫ (j ≫ e.hom)
  let f := fundamentalGroupHom j y
  let g := pointedFundamentalGroupHom e.hom (y ≫ j) z (Category.assoc y j e.hom)
  let B := TwoPrimeSet.primaryCongr p
    (pointedFundamentalGroupEquivOfIso e (y ≫ j) z (Category.assoc y j e.hom))
  have hB (x : AbelianProPQuotient p (π₁ᵉᵗ(y ≫ j))) : AbelianProPQuotient.map p g x = B x := by
    obtain ⟨a, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(y ≫ j)) x
    exact (AbelianProPQuotient.map_apply_mk p g a).trans
      ((congrArg (AbelianProPQuotient.mk p (π₁ᵉᵗ(z)))
        (pointedFundamentalGroupEquivOfIso_apply e (y ≫ j) z (Category.assoc y j e.hom) a).symm
        ).trans (TwoPrimeSet.primaryCongr_apply_mk p _ a).symm)
  have hcomp : g.comp f = fundamentalGroupHom (j ≫ e.hom) y :=
    pointedFundamentalGroupHom_comp j e.hom y (y ≫ j) z rfl (Category.assoc y j e.hom)
  rw [← hcomp, AbelianProPQuotient.map_comp]
  exact MonoidHom.ker_comp_of_injective (AbelianProPQuotient.map p f).toMonoidHom
    (AbelianProPQuotient.map p g).toMonoidHom (fun a b hab =>
      B.injective ((hB a).symm.trans (hab.trans (hB b))))

/-- The chosen model map, with its two original projection equations,
has the same primary kernel as the literal coefficient pullback. -/
theorem primaryCompactificationKernel_eq_of_literalModel
    {E κ F : Type} [Field E] [Field κ] [Field F] [Algebra E κ] [Algebra κ F]
    {U C : Scheme} (c : C ⟶ Spec (.of E)) (j : U ⟶ C) (M : CurveModel κ F)
    (eC : M.C ≅ Limits.pullback c (Spec.algebraMap E κ))
    (heC : eC.hom ≫ Limits.pullback.snd c (Spec.algebraMap E κ) = M.toBase)
    (i : Limits.pullback (Spec.algebraMap E κ) (j ≫ c) ⟶ M.C)
    (hproj : i ≫ eC.hom ≫ Limits.pullback.fst c (Spec.algebraMap E κ) =
      Limits.pullback.snd (Spec.algebraMap E κ) (j ≫ c) ≫ j)
    (hbase : i ≫ M.toBase = Limits.pullback.fst (Spec.algebraMap E κ) (j ≫ c))
    {Ω : Type} [Field Ω]
    (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E κ) (j ≫ c))
    (p : ℕ) [Fact p.Prime] :
    (AbelianProPQuotient.map p (fundamentalGroupHom i y)).toMonoidHom.ker =
      (AbelianProPQuotient.map p (fundamentalGroupHom
        (coefficientModelMap (Spec.algebraMap E κ) c j) y)).toMonoidHom.ker := by
  let b := Spec.algebraMap E κ
  let J := coefficientModelMap b c j
  let S := pullbackSymmetry b c
  have h : J ≫ S.hom = i ≫ eC.hom := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst, hproj]
      exact Limits.pullback.lift_snd _ _ _
    · rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd, heC, hbase]
      exact Limits.pullback.lift_fst _ _ _
  let I := S ≪≫ eC.symm
  have hi : J ≫ I.hom = i := by
    change J ≫ S.hom ≫ eC.inv = i
    rw [← Category.assoc, h, Category.assoc, eC.hom_inv_id, Category.comp_id]
  have hK := primaryCompactificationKernel_eq_of_postcomp_iso J I y p
  rw [hi] at hK
  exact hK

/-- Over a finite extension of a perfect finitely generated field, an
arithmetic-equivariant isomorphism of the primary groups at the original
generic geometric points identifies the two compactification kernels. -/
theorem equivariantPrimary_compactificationKernel_of_finite_extension
    (k E κ : Type) [Field k] [PerfectField k] [Field.FG k]
    [Field E] [Algebra k E] [Module.Finite k E]
    [Field κ] [Algebra E κ] [IsAlgClosure E κ] [IsSepClosure E κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of E)) (c₂ : C₂ ⟶ Spec (.of E))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [IsIntegral (Limits.pullback (Spec.algebraMap E κ) (j₁ ≫ c₁) : Scheme)]
    [IsIntegral (Limits.pullback (Spec.algebraMap E κ) (j₂ ≫ c₂) : Scheme)]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra (Limits.pullback (Spec.algebraMap E κ) (j₁ ≫ c₁)).functionField Ω₁]
    [Algebra (Limits.pullback (Spec.algebraMap E κ) (j₂ ≫ c₂)).functionField Ω₂]
    [IsSepClosure (Limits.pullback (Spec.algebraMap E κ) (j₁ ≫ c₁)).functionField Ω₁]
    [IsSepClosure (Limits.pullback (Spec.algebraMap E κ) (j₂ ≫ c₂)).functionField Ω₂]
    [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
    [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
    [Algebra E U₁.functionField] [Algebra E Ω₁] [IsScalarTower E U₁.functionField Ω₁]
    [Algebra E U₂.functionField] [Algebra E Ω₂] [IsScalarTower E U₂.functionField Ω₂]
    [Algebra κ Ω₁] [IsScalarTower E κ Ω₁] [Algebra κ Ω₂] [IsScalarTower E κ Ω₂]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : E)) :
    let b := Spec.algebraMap E κ
    let Y₁ : Scheme := Limits.pullback b (j₁ ≫ c₁)
    let Y₂ : Scheme := Limits.pullback b (j₂ ≫ c₂)
    let y₁ := Y₁.genericExtensionMorphism Ω₁
    let y₂ := Y₂.genericExtensionMorphism Ω₂
    ∀ (_hz₁ : y₁ ≫ Limits.pullback.snd b (j₁ ≫ c₁) = U₁.genericExtensionMorphism Ω₁)
      (_hz₂ : y₂ ≫ Limits.pullback.snd b (j₂ ≫ c₂) = U₂.genericExtensionMorphism Ω₂)
      (_hκ₁ : y₁ ≫ Limits.pullback.fst b (j₁ ≫ c₁) = Spec.algebraMap κ Ω₁)
      (_hκ₂ : y₂ ≫ Limits.pullback.fst b (j₂ ≫ c₂) = Spec.algebraMap κ Ω₂)
      (A : AbelianProPQuotient p (π₁ᵉᵗ(y₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y₂)))
      (_hA : ∀ s a, A (geometricPrimaryAction E κ c₁ j₁ y₁ p s a) =
        geometricPrimaryAction E κ c₂ j₂ y₂ p s (A a)),
      let J₁ := coefficientModelMap b c₁ j₁
      let J₂ := coefficientModelMap b c₂ j₂
      ((AbelianProPQuotient.map p (fundamentalGroupHom J₁ y₁)).toMonoidHom.ker).map
        A.toMonoidHom =
          (AbelianProPQuotient.map p (fundamentalGroupHom J₂ y₂)).toMonoidHom.ker := by
  intro b Y₁ Y₂ y₁ y₂ hz₁ hz₂ hκ₁ hκ₂ A hA J₁ J₂
  obtain ⟨q, hq⟩ := CharP.exists k
  by_cases hq0 : q = 0
  · subst q
    let : CharP k 0 := hq
    let : CharZero k := CharP.charP_to_charZero k
    let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
    let : CharZero κ := charZero_of_injective_algebraMap (algebraMap E κ).injective
    let : Field.FG E := FieldTheory.fg_of_finiteDimensional k E (inferInstance : Field.FG k)
    let : IsAlgClosed κ := IsAlgClosure.isAlgClosed E
    exact equivariantPrimary_compactificationKernel_without_sections E κ c₁ c₂ j₁ j₂ p A hA
  · let : CharP k q := hq
    let : Fact q.Prime := ⟨(CharP.char_is_prime_or_zero k q).resolve_right hq0⟩
    let : Finite k := FieldTheory.finite_of_perfect_fg_charP k q
    let : Finite E := Module.finite_of_finite k
    exact equivariantPrimary_compactificationKernel_of_finiteField E κ c₁ c₂ j₁ j₂
      y₁ y₂ hz₁ hz₂ hκ₁ hκ₂ p hp A hA

end AnabelianGeometry.WeightFiltration
