module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeometricBoundaryUnits
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverRay
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameInertiaReconstruction
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison

/-! # The cusp inertia bijection and native ray units -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section OriginalNativeCuspRayUnits

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve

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

/-- At each finite constant stage where the original cusps are rational,
the native ray map carries the ordinary-unit images along the chosen cusp bijection. -/
@[expose] def NativeCuspRayUnitsMatch
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂) : Prop :=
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
    let _ : Algebra E WE₁.left.functionField :=
      (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E WE₂.left.functionField :=
      (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let pE₁ := WE₁.left.fromSpecStalk (genericPoint WE₁.left)
    let pE₂ := WE₂.left.fromSpecStalk (genericPoint WE₂.left)
    have hpE₁ : pE₁ ≫ (jE₁ ≫ cE₁) =
        Spec.map (CommRingCat.ofHom (algebraMap E WE₁.left.functionField)) :=
      fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
    have hpE₂ : pE₂ ≫ (jE₂ ≫ cE₂) =
        Spec.map (CommRingCat.ofHom (algebraMap E WE₂.left.functionField)) :=
      fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
    let A₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) pE₁ hpE₁
    let A₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) pE₂ hpE₂
    let _ : Algebra (RatFunc E) WE₁.left.functionField := A₁.val
    let _ : Algebra (RatFunc E) WE₂.left.functionField := A₂.val
    have _ : IsScalarTower E (RatFunc E) WE₁.left.functionField := A₁.property.1
    have _ : IsScalarTower E (RatFunc E) WE₂.left.functionField := A₂.property.1
    have _ : FunctionField E WE₁.left.functionField := A₁.property.2.1
    have _ : FunctionField E WE₂.left.functionField := A₂.property.2.1
    have _ : HasPrincipalDivisors E WE₁.left.functionField :=
      CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) pE₁ hpE₁
    have _ : HasPrincipalDivisors E WE₂.left.functionField :=
      CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) pE₂ hpE₂
    let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
    let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
    let v₁ := fun s : B₁ => constantCoverGeometricPlaceRestrict k κ E c₁ j₁
      (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val
    let v₂ := fun s : B₂ => constantCoverGeometricPlaceRestrict k κ E c₂ j₂
      (originalGeometricBoundaryEquiv k κ c₂ j₂ s).val
    let ρ := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    ∀ (_ : ∀ s, (v₁ s).IsRational) (_ : ∀ s, (v₂ s).IsRational) s,
      ((localRayFactorUnits m₁ (v₁ s)).map (localRayAbsoluteArtin m₁ (v₁ s))).map
        ρ.toMonoidHom =
          (localRayFactorUnits m₂ (v₂ (τ s))).map
            (localRayAbsoluteArtin m₂ (v₂ (τ s)))

/-- A single original cusp bijection works at EVERY actual native constant
stage for the same original marked mixed isomorphism. Ordinary-unit Artin
images are supplied by the actual original inertia, not by a local-decomposition
hypothesis. Each stage uses its original smooth source to construct its
rational presentation and principal-divisor structure internally. -/
theorem existsUnique_original_cuspInertiaBijection_nativeRayUnits
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    let M₁ := tameCuspMarking k κ c₁ j₁
    let M₂ := tameCuspMarking k κ c₂ j₂
    let _ : Algebra (Y₁).functionField Ω₁ := M₁.fieldAlgebra
    let _ : Algebra (Y₂).functionField Ω₂ := M₂.fieldAlgebra
    have _ : IsSepClosure (Y₁).functionField Ω₁ := M₁.geometricClosure
    have _ : IsSepClosure (Y₂).functionField Ω₂ := M₂.geometricClosure
    let _ : ∀ s : S₁, Algebra s.val.toValuationSubring Ω₁ := M₁.placeAlgebra
    let _ : ∀ s : S₂, Algebra s.val.toValuationSubring Ω₂ := M₂.placeAlgebra
    have _ : ∀ s : S₁, IsScalarTower s.val.toValuationSubring
      (Y₁).functionField Ω₁ := M₁.placeTower
    have _ : ∀ s : S₂, IsScalarTower s.val.toValuationSubring
      (Y₂).functionField Ω₂ := M₂.placeTower
    let I₁ := fun s : B₁ => projectedOriginalGeometricInertia k κ c₁ j₁ M₁.overOriginal
      (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val
      (M₁.prime (originalGeometricBoundaryEquiv k κ c₁ j₁ s))
    let I₂ := fun s : B₂ => projectedOriginalGeometricInertia k κ c₂ j₂ M₂.overOriginal
      (originalGeometricBoundaryEquiv k κ c₂ j₂ s).val
      (M₂.prime (originalGeometricBoundaryEquiv k κ c₂ j₂ s))
    let Ψ := TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ
    let hΨ := TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma Set.univ π₁ π₂ Ψ hΨ
    let _ : MulAction Gal(κ/k) B₁ := geometricBoundaryAction k κ c₁ j₁
    let _ : MulAction Gal(κ/k) B₂ := geometricBoundaryAction k κ c₂ j₂
    ∃! τ : B₁ ≃ B₂,
      (∀ s, (I₁ s).map Φab.toMonoidHom = I₂ (τ s)) ∧
      (∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s) ∧
      NativeCuspRayUnitsMatch k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ := by
  intro M₁ M₂ fieldAlgebra₁ fieldAlgebra₂ closure₁ closure₂ placeAlgebra₁ placeAlgebra₂
    placeTower₁ placeTower₂ I₁ I₂ Ψ hΨ Φab action₁ action₂
  let : Fintype k := Fintype.ofFinite k
  have : Field.FG k := ⟨⟨Finset.univ, by rw [Finset.coe_univ, Subfield.closure_univ]⟩⟩
  obtain ⟨τ, hτ, hτ_unique⟩ := tameMarked_existsUnique_pointed_cuspInertiaBijection
    k κ c₁ c₂ j₁ j₂ sigma Set.univ (Set.subset_univ sigma) hprime hr
    x₁ x₂ M₁.overOriginal M₂.overOriginal Ψ hΨ
  refine ⟨τ, ⟨hτ.1, hτ.2, ?_⟩, ?_⟩
  · unfold NativeCuspRayUnitsMatch
    intro E finiteConstants finiteE algebraicClosure separableClosure constantEtale
      WE₁ WE₂ cE₁ cE₂ jE₁ jE₂ coefficient₁ coefficient₂ pE₁ pE₂ hpE₁ hpE₂ A₁ A₂
      rational₁ rational₂ tower₁ tower₂ functionField₁ functionField₂ principal₁ principal₂
      m₁ m₂ v₁ v₂ ρ hsplit₁ hsplit₂ s
    let R₁ := constantCoverGeometricRayProjection k κ E c₁ j₁ Ω₁ sigma
    let R₂ := constantCoverGeometricRayProjection k κ E c₂ j₂ Ω₂ sigma
    have hmap : ρ.toMonoidHom.comp R₁.toMonoidHom =
        R₂.toMonoidHom.comp Φab.toMonoidHom := by
      apply MonoidHom.ext
      intro a
      exact constantCoverRayEquivOfMarked_geometric
        k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a
    let s₁ := originalGeometricBoundaryEquiv k κ c₁ j₁ s
    let s₂ := originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)
    let : Algebra s₁.val.toValuationSubring Ω₁ := placeAlgebra₁ s₁
    let : Algebra s₂.val.toValuationSubring Ω₂ := placeAlgebra₂ s₂
    have : IsScalarTower s₁.val.toValuationSubring (Y₁).functionField Ω₁ := placeTower₁ s₁
    have : IsScalarTower s₂.val.toValuationSubring (Y₂).functionField Ω₂ := placeTower₂ s₂
    have : (M₁.prime s₁).IsMaximal := M₁.primeMaximal s₁
    have : (M₂.prime s₂).IsMaximal := M₂.primeMaximal s₂
    have h₁ := TameGenericMarking.constantCoverGeometricInertia_rayUnitImage
      k κ E c₁ j₁ M₁.toTameGenericMarking sigma s₁.val (hsplit₁ s) (M₁.prime s₁)
    have h₂ := TameGenericMarking.constantCoverGeometricInertia_rayUnitImage
      k κ E c₂ j₂ M₂.toTameGenericMarking sigma s₂.val (hsplit₂ (τ s)) (M₂.prime s₂)
    calc
      _ = ((I₁ s).map R₁.toMonoidHom).map ρ.toMonoidHom :=
        congrArg (Subgroup.map ρ.toMonoidHom) h₁.symm
      _ = (I₁ s).map (ρ.toMonoidHom.comp R₁.toMonoidHom) := Subgroup.map_map _ _ _
      _ = (I₁ s).map (R₂.toMonoidHom.comp Φab.toMonoidHom) :=
        congrArg (fun f => (I₁ s).map f) hmap
      _ = ((I₁ s).map Φab.toMonoidHom).map R₂.toMonoidHom := (Subgroup.map_map _ _ _).symm
      _ = (I₂ (τ s)).map R₂.toMonoidHom := congrArg (Subgroup.map R₂.toMonoidHom) (hτ.1 s)
      _ = _ := h₂
  · intro τ' hτ'
    exact hτ_unique τ' ⟨hτ'.1, hτ'.2.1⟩

end OriginalNativeCuspRayUnits

end EtaleFundamentalGroups.Tame
