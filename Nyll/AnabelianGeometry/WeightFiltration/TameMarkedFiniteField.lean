module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.FiniteFieldTameArithmeticWeight
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryArithmeticNumerics
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameMarkedGeometricPrimary
public import Nyll.EtaleFundamentalGroups.GaloisCovers.GenericPointBaseChange

/-! # Numerical type invariants of the original tame marked group over a finite field -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.FiniteField EtaleFundamentalGroups.Cohomology
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

section OneCurve

variable (k κ : Type) [Field k] [Fintype k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j]
    [IsIntegral (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω]
    [Algebra k U.functionField] [Algebra k Ω] [IsScalarTower k U.functionField Ω]
    [Algebra κ Ω] [IsScalarTower k κ Ω]
    (y : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "z" => y ≫ pullback.snd b (j ≫ c)
local notation "π" => tameArithmeticProjection k κ c j z
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)
local notation "J" => coefficientModelMap b c j

/-- For a compatible original generic point, the actual primary
compactification kernel is the annihilator of the tame Frobenius core. -/
theorem finiteField_tame_primary_weight
    (hz : z = U.genericExtensionMorphism Ω)
    (hκ : y ≫ pullback.fst b (j ≫ c) = Spec.algebraMap κ Ω)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k)) :
    let _moduleD := padicCharacterModule p D
    let A := geometricEtalePrimaryEquivOfTameArithmetic k κ c j y p hp
    ∃ t : π₁ᵗ(c, j, z), π t = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∧
      ∀ a : AbelianProPQuotient p (π₁ᵉᵗ(y)),
        AbelianProPQuotient.map p (fundamentalGroupHom J y) a = 1 ↔
          ∀ χ ∈ LinearMap.scalarPowerCore
              ((padicCharacterPullback p (ContinuousMonoidHom.toContinuousMonoidHom
                (Subgroup.conjNormalContinuousMulEquiv D t))).baseChange ℚ_[p])
              (Fintype.card k : ℚ_[p]), primaryCharacterEvaluation p (A a) χ = 0 := by
  intro _moduleD A
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  let f := j ≫ c
  let Cbar : Scheme := pullback b c
  let cbar : Cbar ⟶ Spec (.of κ) := pullback.fst b c
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  let : CompactSpace (pullback b f : Scheme) := inferInstance
  let : IsIntegral Cbar := IsIntegral.of_isIso (pullbackSymmetry c b).hom
  let : IsIntegrallyClosed Γ(Spec (.of k), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let : Smooth f := by dsimp only [f]; infer_instance
  let : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  let : IsNormalIntegral U := IsNormalIntegral.of_stalks U
    (fun u => (Smooth.isDomain_and_isIntegrallyClosed_stalk f u).2)
  let : Algebra κ Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cbar
  let : IsCurveOver κ Cbar.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cbar
      (RingEquiv.refl _) (fun _ => rfl)
  let : Algebra.EssFiniteType κ Cbar.functionField := essFiniteType_functionField cbar
  let i : (pullback b f : Scheme) ⟶ M.C := J
  let : IsIntegral M.C := M.isIntegral
  let : IsOpenImmersion i :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback b c j).flip inferInstance
  let eC : M.C ≅ pullback c b := pullbackSymmetry b c
  have heC : eC.hom ≫ pullback.snd c b = M.toBase := pullbackSymmetry_hom_comp_snd b c
  have hproj : i ≫ eC.hom ≫ pullback.fst c b = pullback.snd b (j ≫ c) ≫ j :=
    (congrArg (fun m : Cbar ⟶ C => J ≫ m) (pullbackSymmetry_hom_comp_fst b c)).trans
      (pullback.lift_snd _ _ _)
  have hbase : i ≫ M.toBase = pullback.fst b (j ≫ c) := pullback.lift_fst _ _ _
  let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let : Fact ((n : ℕ).Prime) := ⟨(Fact.out : p.Prime)⟩
  obtain ⟨t, ht, hw⟩ := finiteField_tameArithmetic_compactification_eq_one_iff_frobeniusCore
    k κ c j y M eC heC i i.denseRange_of_isOpenImmersion hproj hbase hz hκ n hp
  refine ⟨t, ht, fun a => ?_⟩
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(y)) a
  rw [AbelianProPQuotient.map_apply_mk]
  change _ ↔ ∀ χ ∈ _, primaryCharacterEvaluation p
    (geometricEtalePrimaryEquivOfTameArithmetic k κ c j y p hp
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d)) χ = 0
  rw [geometricEtalePrimaryEquivOfTameArithmetic_apply_mk]
  exact hw d

end OneCurve

/-- The original marked mixed isomorphism over a finite field preserves the
actual geometric primary compactification kernels and hence the numerical type. -/
theorem tameMarked_geometricGenus_and_truncatedBoundary_of_finiteField
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ U₁) (x₂ : Spec (.of Ω₂) ⟶ U₂)
    (sigma sigma' : Set ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma') (hpk : IsUnit (p : k)) :
    let π₁ := tameArithmeticProjection k κ c₁ j₁ x₁
    let π₂ := tameArithmeticProjection k κ c₂ j₂ x₂
    ∀ (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' π₁.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' π₂.toMonoidHom.ker)
      (_he : ∀ a, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (e a) =
        TwoPrimeSet.arithmeticProjection sigma sigma' π₁ a),
      geometricGenus k c₁ = geometricGenus k c₂ ∧
        Nat.card (GeometricBoundaryPoint k κ c₁ j₁) - 1 =
          Nat.card (GeometricBoundaryPoint k κ c₂ j₂) - 1 := by
  intro π₁ π₂ e he
  let : Fintype k := Fintype.ofFinite k
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  let b := Spec.algebraMap k κ
  let Ubar₁ : Scheme := pullback b (j₁ ≫ c₁)
  let Ubar₂ : Scheme := pullback b (j₂ ≫ c₂)
  let : Surjective (j₁ ≫ c₁) := ⟨fun t => ⟨Nonempty.some inferInstance, Subsingleton.elim _ t⟩⟩
  let : Surjective (j₂ ≫ c₂) := ⟨fun t => ⟨Nonempty.some inferInstance, Subsingleton.elim _ t⟩⟩
  let : GeometricallyIntegral (j₁ ≫ c₁) := GeometricallyIntegral.comp_of_isOpenImmersion j₁ c₁
  let : GeometricallyIntegral (j₂ ≫ c₂) := GeometricallyIntegral.comp_of_isOpenImmersion j₂ c₂
  let : GeometricallyConnected (j₁ ≫ c₁) := GeometricallyIrreducible.geometricallyConnected _
  let : GeometricallyConnected (j₂ ≫ c₂) := GeometricallyIrreducible.geometricallyConnected _
  let : IsIntegral Ubar₁ := GeometricallyIntegral.geometrically_isIntegral (f := j₁ ≫ c₁) b
    (pullback.snd b (j₁ ≫ c₁)) (pullback.fst b (j₁ ≫ c₁))
    (CategoryTheory.IsPullback.of_hasPullback b (j₁ ≫ c₁)).flip
  let : IsIntegral Ubar₂ := GeometricallyIntegral.geometrically_isIntegral (f := j₂ ≫ c₂) b
    (pullback.snd b (j₂ ≫ c₂)) (pullback.fst b (j₂ ≫ c₂))
    (CategoryTheory.IsPullback.of_hasPullback b (j₂ ≫ c₂)).flip
  let L₁ := SeparableClosure U₁.functionField
  let L₂ := SeparableClosure U₂.functionField
  let : Algebra k U₁.functionField := stalkAlgebra (j₁ ≫ c₁) (genericPoint U₁)
  let : Algebra k U₂.functionField := stalkAlgebra (j₂ ≫ c₂) (genericPoint U₂)
  let : Algebra k L₁ :=
    ((algebraMap U₁.functionField L₁).comp (algebraMap k U₁.functionField)).toAlgebra
  let : Algebra k L₂ :=
    ((algebraMap U₂.functionField L₂).comp (algebraMap k U₂.functionField)).toAlgebra
  let : IsScalarTower k U₁.functionField L₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k U₂.functionField L₂ := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨a₁, y₁, hz₁, hκ₁⟩ := exists_genericPoint_geometricBaseChange k κ L₁ (j₁ ≫ c₁)
  obtain ⟨a₂, y₂, hz₂, hκ₂⟩ := exists_genericPoint_geometricBaseChange k κ L₂ (j₂ ≫ c₂)
  let : Algebra κ L₁ := a₁.toRingHom.toAlgebra
  let : Algebra κ L₂ := a₂.toRingHom.toAlgebra
  let : IsScalarTower k κ L₁ := IsScalarTower.of_algebraMap_eq' a₁.comp_algebraMap.symm
  let : IsScalarTower k κ L₂ := IsScalarTower.of_algebraMap_eq' a₂.comp_algebraMap.symm
  let z₁ := y₁ ≫ pullback.snd b (j₁ ≫ c₁)
  let z₂ := y₂ ≫ pullback.snd b (j₂ ≫ c₂)
  let πt₁ := tameArithmeticProjection k κ c₁ j₁ z₁
  let πt₂ := tameArithmeticProjection k κ c₂ j₂ z₂
  obtain ⟨T₁, hT₁⟩ := exists_tameArithmeticPreservingBasepointEquiv k κ c₁ j₁ x₁ z₁
  obtain ⟨T₂, hT₂⟩ := exists_tameArithmeticPreservingBasepointEquiv k κ c₂ j₂ x₂ z₂
  let B₁ := TwoPrimeSet.arithmeticCongr sigma sigma' π₁ πt₁ T₁ hT₁
  let B₂ := TwoPrimeSet.arithmeticCongr sigma sigma' π₂ πt₂ T₂ hT₂
  let R := B₁.symm.trans (e.trans B₂)
  have hR (a : TwoPrimeSet.ArithmeticQuotient sigma sigma' πt₁.toMonoidHom.ker) :
      TwoPrimeSet.arithmeticProjection sigma sigma' πt₂ (R a) =
        TwoPrimeSet.arithmeticProjection sigma sigma' πt₁ a := by
    change TwoPrimeSet.arithmeticProjection sigma sigma' πt₂ (B₂ (e (B₁.symm a))) = _
    rw [TwoPrimeSet.arithmeticCongr_over_base, he,
      ← TwoPrimeSet.arithmeticCongr_over_base sigma sigma' π₁ πt₁ T₁ hT₁, B₁.apply_symm_apply]
  let F := TwoPrimeSet.primaryGeometricEquivOfMarked sigma sigma' p hp πt₁ πt₂ R hR
  let A₁ := geometricEtalePrimaryEquivOfTameArithmetic k κ c₁ j₁ y₁ p hpk
  let A₂ := geometricEtalePrimaryEquivOfTameArithmetic k κ c₂ j₂ y₂ p hpk
  let E := A₁.trans (F.trans A₂.symm)
  obtain ⟨t₁, ht₁, hW₁⟩ := finiteField_tame_primary_weight k κ c₁ j₁ y₁ hz₁ hκ₁ p hpk
  obtain ⟨t₂, ht₂, hW₂⟩ := finiteField_tame_primary_weight k κ c₂ j₂ y₂ hz₂ hκ₂ p hpk
  let q₁ := TwoPrimeSet.arithmeticMk sigma sigma' πt₁.toMonoidHom.ker
  let q₂ := TwoPrimeSet.arithmeticMk sigma sigma' πt₂.toMonoidHom.ker
  obtain ⟨t₂', ht₂'⟩ := TwoPrimeSet.arithmeticMk_surjective sigma sigma' πt₂.toMonoidHom.ker
    (R (q₁ t₁))
  have heq : πt₂ t₂' = πt₂ t₂ := by
    rw [ht₂, ← ht₁]
    change TwoPrimeSet.arithmeticProjection sigma sigma' πt₂ (q₂ t₂') =
      TwoPrimeSet.arithmeticProjection sigma sigma' πt₁ (q₁ t₁)
    rw [ht₂', hR]
  let D₁ := πt₁.toMonoidHom.ker
  let D₂ := πt₂.toMonoidHom.ker
  let _moduleD₁ := padicCharacterModule p D₁
  let _moduleD₂ := padicCharacterModule p D₂
  let s₁ := ContinuousMonoidHom.toContinuousMonoidHom (Subgroup.conjNormalContinuousMulEquiv D₁ t₁)
  let s₂ := ContinuousMonoidHom.toContinuousMonoidHom (Subgroup.conjNormalContinuousMulEquiv D₂ t₂)
  have hF (a : AbelianProPQuotient p D₁) :
      F (AbelianProPQuotient.map p s₁ a) = AbelianProPQuotient.map p s₂ (F a) := by
    exact (TwoPrimeSet.primaryGeometricEquivOfMarked_conjugation
      sigma sigma' p hp πt₁ πt₂ R hR t₁ t₂' ht₂'.symm a).trans
      (tameArithmeticPrimary_conjugation_of_same_projection k κ c₂ j₂ y₂ p hpk t₂' t₂ heq (F a))
  let f₁ := AbelianProPQuotient.map p (fundamentalGroupHom (coefficientModelMap b c₁ j₁) y₁)
  let f₂ := AbelianProPQuotient.map p (fundamentalGroupHom (coefficientModelMap b c₂ j₂) y₂)
  have hcomp (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) : f₁ a = 1 ↔ f₂ (E a) = 1 := by
    have H := primary_frobeniusCore_annihilator_iff p F s₁ s₂ hF (Fintype.card k) (A₁ a)
    have hAE : A₂ (E a) = F (A₁ a) := A₂.apply_symm_apply _
    have h₂ := hW₂ (E a)
    change f₂ (E a) = 1 ↔ ∀ χ ∈ _, primaryCharacterEvaluation p (A₂ (E a)) χ = 0 at h₂
    rw [hAE] at h₂
    exact (hW₁ a).trans (H.trans h₂.symm)
  have hker : f₁.toMonoidHom.ker.map E.toMonoidHom = f₂.toMonoidHom.ker := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hcomp a).mp ha
    · intro hv
      refine ⟨E.symm v, (hcomp (E.symm v)).mpr ?_, E.apply_symm_apply v⟩
      rw [E.apply_symm_apply]
      exact hv
  have hpκ : IsUnit (p : κ) := by simpa only [map_natCast] using hpk.map (algebraMap k κ)
  exact primary_geometricGenus_and_truncatedBoundary_of_mapped_kernel
    k κ c₁ c₂ j₁ j₂ y₁ y₂ p hpκ E hker

end AnabelianGeometry.WeightFiltration
