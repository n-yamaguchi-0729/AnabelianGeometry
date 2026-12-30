/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.NativeGeometricPointCorrespondence
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverRay

/-! # Marked point correspondence for proper curves over finite fields -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open FunctionField.RayClass LocalClassFieldTheory
open AnabelianGeometry.WeightFiltration AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

variable (sigma : Set ℕ)

variable
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁
        (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))).toMonoidHom.ker
    ≃ₜ* ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂
        (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))).toMonoidHom.ker)

variable
  (hΦ :
    let t₁ := tameArithmeticProjection k κ c₁ j₁
      (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))
    let t₂ := tameArithmeticProjection k κ c₂ j₂
      (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))
    let Q₁ := ArithmeticQuotient sigma t₁.toMonoidHom.ker
    let Q₂ := ArithmeticQuotient sigma t₂.toMonoidHom.ker
    let p₁ : Q₁ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₁
    let p₂ : Q₂ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₂
    let e : Q₁ ≃* Q₂ := ContinuousMulEquiv.toMulEquiv Φ
    ∀ z : Q₁, p₂.toMonoidHom.toFun (e.toFun z) = p₁.toMonoidHom.toFun z)


local notation "T[" K "]" => Over.mk (Spec.algebraMap k K)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)


/-- The actual constant cover of a proper positive-genus pair has a
Frobenius-preserving bijection of its original open points. -/
theorem exists_originalMarkedProperOpenPointStage
    [IsIso j₁] [IsIso j₂]
    (hg₁ : 0 < SmoothProperCurve.geometricGenus k c₁)
    (hg₂ : 0 < SmoothProperCurve.geometricGenus k c₂)
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p)
    (E : IntermediateField k κ) [FiniteDimensional k E] :
    ∃ e : (T[E] ⟶ O₁) ≃ (T[E] ⟶ O₂),
      OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E e := by
  let _ : Finite E := Module.finite_of_finite k
  let _ : IsAlgClosure E κ :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  let _ : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let _ : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let ZE₁ := constantBaseChangeCompactification k E (j₁ ≫ c₁)
  let ZE₂ := constantBaseChangeCompactification k E (j₂ ≫ c₂)
  let _ : Algebra E ZE₁.functionField := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let _ : Algebra E ZE₂.functionField := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let sE₁ := jacobianBoundaryStageFieldAlgebra k E c₁ j₁
  let sE₂ := jacobianBoundaryStageFieldAlgebra k E c₂ j₂
  let _ : Algebra (RatFunc E) ZE₁.functionField := sE₁.val
  let _ : Algebra (RatFunc E) ZE₂.functionField := sE₂.val
  let _ : IsScalarTower E (RatFunc E) ZE₁.functionField := sE₁.property.1
  let _ : IsScalarTower E (RatFunc E) ZE₂.functionField := sE₂.property.1
  let _ : FunctionField E ZE₁.functionField := sE₁.property.2.1
  let _ : FunctionField E ZE₂.functionField := sE₂.property.2.1
  let _ : HasPrincipalDivisors E ZE₁.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₁ j₁
  let _ : HasPrincipalDivisors E ZE₂.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₂ j₂
  let fE₁ (P : T[E] ⟶ O₁) :=
    rationalPointRayFrobenius cE₁ jE₁ (constantCoverRationalPointOfOriginal c₁ j₁ P)
  let fE₂ (Q : T[E] ⟶ O₂) :=
    rationalPointRayFrobenius cE₂ jE₂ (constantCoverRationalPointOfOriginal c₂ j₂ Q)
  let ρE := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  have : GeometricallyIntegral cE₂ :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.fst
      (originalConstantFieldCover k E).hom c₂))
  have hgE₂ : 0 < SmoothProperCurve.geometricGenus E cE₂ := by
    rw [constantCover_geometricGenus_eq k E κ c₂]
    exact hg₂
  obtain ⟨v, hv, _⟩ := existsUnique_constantCoverProperRayRationalPointEquiv
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ hg₁ hg₂ ℓ p hℓ hℓp
  let b₁ := constantCoverRationalPointOfOriginalEquiv (E := E) c₁ j₁
  let b₂ := constantCoverRationalPointOfOriginalEquiv (E := E) c₂ j₂
  let e := b₁.trans (v.trans b₂.symm)
  have he (P : T[E] ⟶ O₁) : b₂ (e P) = v (b₁ P) := b₂.apply_symm_apply _
  have hsep : Function.Injective fE₂ :=
    (rationalPointRayFrobenius_injective_of_genus_pos cE₂ jE₂ hgE₂).comp b₂.injective
  refine ⟨e, ?_⟩
  have hFrob (P : T[E] ⟶ O₁) : fE₂ (e P) = ρE (fE₁ P) := by
    have hval : fE₂ (e P) = rationalPointRayFrobenius cE₂ jE₂ (v (b₁ P)) :=
      congrArg (fun Q => rationalPointRayFrobenius cE₂ jE₂ Q) (he P)
    exact hval.trans (hv (b₁ P))
  exact ⟨hFrob, hsep⟩

variable {degree₂ : ℕ} (D₂ : RelEffCartierDiv c₂ degree₂ (𝟙 (Spec (.of k))))
  (hD₂ : let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    (boundaryCurveModel c₂ j₂).functionFieldModulus D₂ = Inertia.openSourceBoundaryModulus c₂ j₂)

omit [IsAlgClosed κ] in
/-- A geometric point map extending a finite marked map supplies exactly
the finite correspondence used in the original Abel–Jacobi diagram. -/
theorem originalMarkedPointCorrespondenceAtStage_of_frobenius
    (E : IntermediateField k κ) [FiniteDimensional k E]
    (u : (T[κ] ⟶ O₁) ≃ (T[κ] ⟶ O₂))
    (e : (T[E] ⟶ O₁) ≃ (T[E] ⟶ O₂))
    (hStage : OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E e)
    (hExtend : ∀ P : T[E] ⟶ O₁,
      u (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ e P) :
    originalMarkedPointCorrespondenceAtStage k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₂ hD₂ E u := by
  let _ : Finite E := Module.finite_of_finite k
  let _ : IsAlgClosure E κ :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  let _ : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let _ : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let ZE₁ := constantBaseChangeCompactification k E (j₁ ≫ c₁)
  let ZE₂ := constantBaseChangeCompactification k E (j₂ ≫ c₂)
  let _ : Algebra E ZE₁.functionField := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let _ : Algebra E ZE₂.functionField := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let sE₁ := jacobianBoundaryStageFieldAlgebra k E c₁ j₁
  let sE₂ := jacobianBoundaryStageFieldAlgebra k E c₂ j₂
  let _ : Algebra (RatFunc E) ZE₁.functionField := sE₁.val
  let _ : Algebra (RatFunc E) ZE₂.functionField := sE₂.val
  let _ : IsScalarTower E (RatFunc E) ZE₁.functionField := sE₁.property.1
  let _ : IsScalarTower E (RatFunc E) ZE₂.functionField := sE₂.property.1
  let _ : FunctionField E ZE₁.functionField := sE₁.property.2.1
  let _ : FunctionField E ZE₂.functionField := sE₂.property.2.1
  let _ : HasPrincipalDivisors E ZE₁.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₁ j₁
  let _ : HasPrincipalDivisors E ZE₂.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₂ j₂
  let fE₁ (P : T[E] ⟶ O₁) :=
    rationalPointRayFrobenius cE₁ jE₁ (constantCoverRationalPointOfOriginal c₁ j₁ P)
  let fE₂ (Q : T[E] ⟶ O₂) :=
    rationalPointRayFrobenius cE₂ jE₂ (constantCoverRationalPointOfOriginal c₂ j₂ Q)
  let ρE := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let b₁ := constantCoverRationalPointOfOriginalEquiv (E := E) c₁ j₁
  let b₂ := constantCoverRationalPointOfOriginalEquiv (E := E) c₂ j₂
  let eN := b₁.symm.trans (e.trans b₂)
  have hmap (P : _) : eN P = b₂ (e (b₁.symm P)) := rfl
  unfold originalMarkedPointCorrespondenceAtStage
  refine ⟨eN, ?_, ?_⟩
  · intro P
    have h := hStage.1 (b₁.symm P)
    change fE₂ (e (b₁.symm P)) = ρE (rationalPointRayFrobenius cE₁ jE₁ (b₁ (b₁.symm P))) at h
    rw [b₁.apply_symm_apply P] at h
    exact h
  · intro P
    let a := intermediateFieldPointMap E
    let jD := tameBoundaryComplementHom c₂ j₂ D₂ hD₂
    have hp : eN (b₁ P) = b₂ (e P) := (hmap (b₁ P)).trans
      (congrArg (fun Q => b₂ (e Q)) (b₁.symm_apply_apply P))
    have hBoundary := (congrArg (originalBoundaryPointOfConstantCover c₂ j₂ D₂ hD₂) hp).trans
      (originalBoundaryPointOfConstantCover_ofOriginal c₂ j₂ D₂ hD₂ (e P))
    exact (congrArg (· ≫ jD) (hExtend P)).trans
      ((Category.assoc a (e P) jD).trans (congrArg (a ≫ ·) hBoundary.symm))

/-- The marked mixed isomorphism of proper positive-genus curves supplies
the geometric-point correspondence with the prescribed Frobenius comparison
at every finite coefficient field. -/
theorem exists_originalMarkedProperPointCorrespondence
    [IsIso j₁] [IsIso j₂]
    (hg₁ : 0 < SmoothProperCurve.geometricGenus k c₁)
    (hg₂ : 0 < SmoothProperCurve.geometricGenus k c₂)
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    ∃ u : (T[κ] ⟶ O₁) ≃ (T[κ] ⟶ O₂),
      ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E),
        let _ : FiniteDimensional k E := hE
        originalMarkedPointCorrespondenceAtStage k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₂ hD₂ E u := by
  let B : IntermediateField k κ := ⊥
  have : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (⊥ : IntermediateField k κ))
  let e (E : IntermediateField k κ) (hE : FiniteDimensional k E) (_ : B ≤ E) :=
    let _ : FiniteDimensional k E := hE
    (exists_originalMarkedProperOpenPointStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ
      hg₁ hg₂ ℓ p hℓ hℓp E).choose
  have he (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E) :
      let _ : FiniteDimensional k E := hE
      OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E (e E hE hBE) := by
    let _ : FiniteDimensional k E := hE
    exact (exists_originalMarkedProperOpenPointStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ
      hg₁ hg₂ ℓ p hℓ hℓp E).choose_spec
  obtain ⟨u, hu, _⟩ := existsUnique_originalMarkedOpenPointEquiv_of_frobeniusStages
    k κ c₁ c₂ j₁ j₂ sigma Φ hΦ B e he
  refine ⟨u, fun E hE => ?_⟩
  let _ : FiniteDimensional k E := hE
  exact originalMarkedPointCorrespondenceAtStage_of_frobenius k κ c₁ c₂ j₁ j₂ sigma Φ hΦ
    D₂ hD₂ E u (e E hE bot_le) (he E hE bot_le) (hu E hE bot_le)

end EtaleFundamentalGroups.Tame
