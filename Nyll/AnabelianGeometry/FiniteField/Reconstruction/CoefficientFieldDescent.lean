module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricSourceField
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameCuspMarkingBasic
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalOpenPairCoefficients
public import Nyll.GaloisCohomology.FieldTheory.FiniteConstantComposita

/-! # Descent of field equivalences to finite constant extensions -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section OriginalNativeCuspRayUnits

open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration

open AlgebraicCurve FunctionField.RayClass LocalClassFieldTheory

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

open TopologicalSpace

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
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

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂

local notation "S₁" => OriginalGeometricBoundaryPlace k κ c₁ j₁

local notation "S₂" => OriginalGeometricBoundaryPlace k κ c₂ j₂

local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)

local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

open scoped BigOperators

omit [IsNormalIntegral C₁] [IsNormalIntegral X₁] [IsLocallyNoetherian X₁] [CompactSpace X₁]
  [QuasiSeparatedSpace X₁] [IsNormalIntegral C₂] [IsNormalIntegral X₂] [IsLocallyNoetherian X₂]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  [GeometricallyConnected c₁] [GeometricallyConnected c₂] in
/-- Commutation with the actual coefficient action descends a geometric
field isomorphism to the original function fields. The fixed-field theorem
uses the literal original projections, so the resulting square retains
those same field embeddings. -/
theorem existsUnique_original_fieldEquiv_of_coefficientAction
    (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (hcommute : ∀ (γ : Gal(κ/k)) (z : (Y₁).functionField),
      ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
        coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z)) :
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let p₁ := Limits.pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
    let p₂ := Limits.pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)
    let hp₁ := TameGenericMarking.projection_denseRange k κ (j₁ ≫ c₁) M₁
    let hp₂ := TameGenericMarking.projection_denseRange k κ (j₂ ≫ c₂) M₂
    ∃! ψ₀ : X₁.functionField ≃+* X₂.functionField,
      ∀ z, p₂.denseFieldMap hp₂ (ψ₀ z) = ψ (p₁.denseFieldMap hp₁ z) := by
  intro M₁ M₂ p₁ p₂ hp₁ hp₂
  classical
  let : Fintype k := Fintype.ofFinite k
  let γ := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  let i₁ := p₁.denseFieldMap hp₁
  let i₂ := p₂.denseFieldMap hp₂
  have hfixed₁ (z : (Y₁).functionField) :
      coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z = z ↔
        z ∈ Set.range i₁ :=
    originalGeometricOpenPair_frobenius_fixed_iff k κ c₁ j₁ hp₁ z
  have hfixed₂ (z : (Y₂).functionField) :
      coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ z = z ↔
        z ∈ Set.range i₂ :=
    originalGeometricOpenPair_frobenius_fixed_iff k κ c₂ j₂ hp₂ z
  have hforward (z : (Y₁).functionField) (hz : z ∈ i₁.fieldRange) :
      ψ z ∈ i₂.fieldRange :=
    (hfixed₂ (ψ z)).mp ((hcommute γ z).symm.trans
      (congrArg ψ ((hfixed₁ z).mpr hz)))
  have hbackward (z : (Y₂).functionField) (hz : z ∈ i₂.fieldRange) :
      ψ.symm z ∈ i₁.fieldRange := by
    apply (hfixed₁ (ψ.symm z)).mp
    apply ψ.injective
    rw [hcommute, ψ.apply_symm_apply]
    exact (hfixed₂ z).mpr hz
  have hrange : i₁.fieldRange.map ψ.toRingHom = i₂.fieldRange := by
    apply le_antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact hforward w hw
    · intro z hz
      exact ⟨ψ.symm z, hbackward z hz, ψ.apply_symm_apply z⟩
  exact FieldTheory.existsUnique_ringEquiv_of_fieldRange_map_eq i₁ i₂ ψ hrange

omit [IsIntegral C₁] [IsNormalIntegral C₁] [IsLocallyNoetherian X₁] [CompactSpace X₁]
  [QuasiSeparatedSpace X₁] [IsIntegral C₂] [IsNormalIntegral C₂] [IsLocallyNoetherian X₂]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  [GeometricallyConnected c₁] [GeometricallyConnected c₂] in
/-- An original field isomorphism with its actual geometric extension
descends that same extension to every native finite constant cover. All
finite-stage embeddings and the possibly nontrivial scalar automorphisms
are retained. -/
theorem exists_constantCover_fieldEquiv_of_original
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (hcoeff : ∀ a, ψ (algebraMap κ (Y₁).functionField a) =
      algebraMap κ (Y₂).functionField (σ a))
    (ψ₀ : X₁.functionField ≃+* X₂.functionField) :
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let p₁ := Limits.pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
    let p₂ := Limits.pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)
    let hp₁ := TameGenericMarking.projection_denseRange k κ (j₁ ≫ c₁) M₁
    let hp₂ := TameGenericMarking.projection_denseRange k κ (j₂ ≫ c₂) M₂
    (∀ z, ψ (p₁.denseFieldMap hp₁ z) = p₂.denseFieldMap hp₂ (ψ₀ z)) →
    ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
      have _ : Finite E := Module.finite_of_finite k
      have _ : IsAlgClosure E κ :=
        ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
      have _ : IsSepClosure E κ :=
        ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
      have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
        constantField_specMap_isFiniteEtale k E
      let WE₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)
      let WE₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
      let cE₁ := constantBaseChangeCompactificationStructure k E c₁
      let cE₂ := constantBaseChangeCompactificationStructure k E c₂
      let jE₁ := constantBaseChangeOpen k E c₁ j₁
      let jE₂ := constantBaseChangeOpen k E c₂ j₂
      ∃ σE : E ≃+* E,
        (∀ a, σ (algebraMap E κ a) = algebraMap E κ (σE a)) ∧
        ∃! e : WE₁.left.functionField ≃+* WE₂.left.functionField,
          (∀ z, constantCoverGeometricFunctionFieldMap k κ E c₂ j₂ (e z) =
            ψ (constantCoverGeometricFunctionFieldMap k κ E c₁ j₁ z)) ∧
          ∀ a, e (baseToFunctionField (jE₁ ≫ cE₁) a) =
            baseToFunctionField (jE₂ ≫ cE₂) (σE a) := by
  intro M₁ M₂ p₁ p₂ hp₁ hp₂ hψ₀ E finiteE finiteCardE closureE separableE etaleE
    WE₁ WE₂ cE₁ cE₂ jE₁ jE₂
  have : IrreducibleSpace Y₁ :=
    @irreducibleSpace_of_isIntegral Y₁ (originalGeometricOpen_isIntegral k κ c₁ j₁)
  have : IrreducibleSpace Y₂ :=
    @irreducibleSpace_of_isIntegral Y₂ (originalGeometricOpen_isIntegral k κ c₂ j₂)
  let : Algebra X₁.functionField (Y₁).functionField := (p₁.denseFieldMap hp₁).toAlgebra
  let : Algebra X₂.functionField (Y₂).functionField := (p₂.denseFieldMap hp₂).toAlgebra
  let β₁ := constantCoverGeometricFunctionFieldMap k κ E c₁ j₁
  let β₂ := constantCoverGeometricFunctionFieldMap k κ E c₂ j₂
  have hmap : β₁.fieldRange.map ψ.toRingHom = β₂.fieldRange := by
    rw [TameGenericMarking.constantCoverGeometricFunctionFieldMap_range k κ E c₁ j₁ M₁,
      TameGenericMarking.constantCoverGeometricFunctionFieldMap_range k κ E c₂ j₂ M₂]
    have h := FieldTheory.finiteConstantCompositum_map_eq_of_baseEquiv E σ ψ hcoeff ψ₀ hψ₀
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield] at h
    exact h
  obtain ⟨e, he, he_unique⟩ :=
    FieldTheory.existsUnique_ringEquiv_of_fieldRange_map_eq β₁ β₂ ψ hmap
  obtain ⟨σE, hσE, _⟩ := FieldTheory.exists_unique_finiteConstantRingEquiv
    (k₁ := E) (k₂ := E) rfl σ
  refine ⟨σE, hσE, e, ⟨he, ?_⟩, fun e' he' => he_unique e' he'.1⟩
  intro a
  apply β₂.injective
  calc
    β₂ (e (baseToFunctionField (jE₁ ≫ cE₁) a)) =
        ψ (β₁ (baseToFunctionField (jE₁ ≫ cE₁) a)) := he _
    _ = ψ (algebraMap κ (Y₁).functionField (algebraMap E κ a)) :=
      congrArg ψ (RingHom.congr_fun
        (constantCoverGeometricFunctionFieldMap_coefficient k κ E c₁ j₁) a)
    _ = algebraMap κ (Y₂).functionField (σ (algebraMap E κ a)) := hcoeff _
    _ = algebraMap κ (Y₂).functionField (algebraMap E κ (σE a)) := by rw [hσE]
    _ = β₂ (baseToFunctionField (jE₂ ≫ cE₂) (σE a)) :=
      (RingHom.congr_fun
        (constantCoverGeometricFunctionFieldMap_coefficient k κ E c₂ j₂) (σE a)).symm

omit [IsIntegral C₁] [IsNormalIntegral C₁] [IsLocallyNoetherian X₁] [CompactSpace X₁]
  [QuasiSeparatedSpace X₁] [IsIntegral C₂] [IsNormalIntegral C₂] [IsLocallyNoetherian X₂]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  [GeometricallyConnected c₁] [GeometricallyConnected c₂] in
/-- A coefficient-semilinear equivalence of the original geometric function
fields descends uniquely to their actual finite constant covers on a cofinal
tail. Every stage retains both literal embeddings and the restriction of the
same coefficient automorphism; no linearity over the finite ground field is
inferred. Applied to the preceding reconstruction, this retains its same map. -/
theorem exists_cofinal_constantCover_fieldEquiv
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (hcoeff : ∀ a, ψ (algebraMap κ (Y₁).functionField a) =
      algebraMap κ (Y₂).functionField (σ a))
    (D : IntermediateField k κ) [FiniteDimensional k D] :
    ∃ E₀ : IntermediateField k κ, FiniteDimensional k E₀ ∧ D ≤ E₀ ∧
      ∀ (E : IntermediateField k κ) [FiniteDimensional k E], E₀ ≤ E →
        have _ : Finite E := Module.finite_of_finite k
        have _ : IsAlgClosure E κ :=
          ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
        have _ : IsSepClosure E κ :=
          ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
        have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
          constantField_specMap_isFiniteEtale k E
        let WE₁ := CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))
          (originalConstantFieldCover k E)
        let WE₂ := CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))
          (originalConstantFieldCover k E)
        let cE₁ := constantBaseChangeCompactificationStructure k E c₁
        let cE₂ := constantBaseChangeCompactificationStructure k E c₂
        let jE₁ := constantBaseChangeOpen k E c₁ j₁
        let jE₂ := constantBaseChangeOpen k E c₂ j₂
        ∃ σE : E ≃+* E,
          (∀ a, σ (algebraMap E κ a) = algebraMap E κ (σE a)) ∧
          ∃! e : WE₁.left.functionField ≃+* WE₂.left.functionField,
            (∀ z, constantCoverGeometricFunctionFieldMap k κ E c₂ j₂ (e z) =
              ψ (constantCoverGeometricFunctionFieldMap k κ E c₁ j₁ z)) ∧
            ∀ a, e (baseToFunctionField (jE₁ ≫ cE₁) a) =
              baseToFunctionField (jE₂ ≫ cE₂) (σE a) := by
  have : IrreducibleSpace Y₁ :=
    @irreducibleSpace_of_isIntegral Y₁ (originalGeometricOpen_isIntegral k κ c₁ j₁)
  have : IrreducibleSpace Y₂ :=
    @irreducibleSpace_of_isIntegral Y₂ (originalGeometricOpen_isIntegral k κ c₂ j₂)
  let : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  have : Algebra.EssFiniteType k X₁.functionField := essFiniteType_functionField (j₁ ≫ c₁)
  have : Algebra.EssFiniteType k X₂.functionField := essFiniteType_functionField (j₂ ≫ c₂)
  let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
  let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
  let p₁ := Limits.pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
  let p₂ := Limits.pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)
  let q₁ := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁ ≫
    Limits.pullback.fst (Spec.algebraMap k κ) c₁
  let q₂ := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂ ≫
    Limits.pullback.fst (Spec.algebraMap k κ) c₂
  let hp₁ := TameGenericMarking.projection_denseRange k κ (j₁ ≫ c₁) M₁
  let hp₂ := TameGenericMarking.projection_denseRange k κ (j₂ ≫ c₂) M₂
  let : Algebra X₁.functionField (Y₁).functionField := (p₁.denseFieldMap hp₁).toAlgebra
  let : Algebra X₂.functionField (Y₂).functionField := (p₂.denseFieldMap hp₂).toAlgebra
  have hsq₁ : IsPullback p₁ q₁ (j₁ ≫ c₁) (Spec.algebraMap k κ) := by
    rw [show q₁ = Limits.pullback.fst (Spec.algebraMap k κ) (j₁ ≫ c₁) from
      originalGeometricOpen_structure k κ c₁ j₁]
    exact (IsPullback.of_hasPullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).flip
  have hsq₂ : IsPullback p₂ q₂ (j₂ ≫ c₂) (Spec.algebraMap k κ) := by
    rw [show q₂ = Limits.pullback.fst (Spec.algebraMap k κ) (j₂ ≫ c₂) from
      originalGeometricOpen_structure k κ c₂ j₂]
    exact (IsPullback.of_hasPullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).flip
  have hgen₁ : IntermediateField.adjoin X₁.functionField
      (Set.range (algebraMap κ (Y₁).functionField)) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra X₁.functionField _
      (constantPullback_functionField_isIntegral_and_adjoin (j₁ ≫ c₁) p₁ q₁ hsq₁ hp₁).2
  have hgen₂ : IntermediateField.adjoin X₂.functionField
      (Set.range (algebraMap κ (Y₂).functionField)) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra X₂.functionField _
      (constantPullback_functionField_isIntegral_and_adjoin (j₂ ≫ c₂) p₂ q₂ hsq₂ hp₂).2
  obtain ⟨E₀, hE₀, hDE₀, htail⟩ :=
    FieldTheory.exists_cofinal_finiteConstantComposita_map_eq hgen₁ hgen₂ σ ψ hcoeff D
  refine ⟨E₀, hE₀, hDE₀, ?_⟩
  intro E finiteE hE₀E finiteCardE closureE separableE etaleE WE₁ WE₂ cE₁ cE₂ jE₁ jE₂
  let β₁ := constantCoverGeometricFunctionFieldMap k κ E c₁ j₁
  let β₂ := constantCoverGeometricFunctionFieldMap k κ E c₂ j₂
  have hmap : β₁.fieldRange.map ψ.toRingHom = β₂.fieldRange := by
    rw [TameGenericMarking.constantCoverGeometricFunctionFieldMap_range k κ E c₁ j₁ M₁,
      TameGenericMarking.constantCoverGeometricFunctionFieldMap_range k κ E c₂ j₂ M₂]
    have h := htail E hE₀E
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield] at h
    exact h
  obtain ⟨e, he, he_unique⟩ :=
    FieldTheory.existsUnique_ringEquiv_of_fieldRange_map_eq β₁ β₂ ψ hmap
  obtain ⟨σE, hσE, _⟩ := FieldTheory.exists_unique_finiteConstantRingEquiv
    (k₁ := E) (k₂ := E) rfl σ
  refine ⟨σE, hσE, e, ⟨he, ?_⟩, fun e' he' => he_unique e' he'.1⟩
  intro a
  apply β₂.injective
  calc
    β₂ (e (baseToFunctionField (jE₁ ≫ cE₁) a)) =
        ψ (β₁ (baseToFunctionField (jE₁ ≫ cE₁) a)) := he _
    _ = ψ (algebraMap κ (Y₁).functionField (algebraMap E κ a)) :=
      congrArg ψ (DFunLike.congr_fun
        (constantCoverGeometricFunctionFieldMap_coefficient k κ E c₁ j₁) a)
    _ = algebraMap κ (Y₂).functionField (σ (algebraMap E κ a)) := hcoeff _
    _ = algebraMap κ (Y₂).functionField (algebraMap E κ (σE a)) := by rw [hσE]
    _ = β₂ (baseToFunctionField (jE₂ ≫ cE₂) (σE a)) :=
      (DFunLike.congr_fun
        (constantCoverGeometricFunctionFieldMap_coefficient k κ E c₂ j₂) (σE a)).symm

end OriginalNativeCuspRayUnits

end EtaleFundamentalGroups.Tame
