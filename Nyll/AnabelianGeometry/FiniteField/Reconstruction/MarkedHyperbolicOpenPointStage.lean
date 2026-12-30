/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.NativeGeometricPointCorrespondence
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverPointFrobeniusTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRayTower

public import Nyll.AnabelianGeometry.FiniteField.OriginalOpenBoundaryGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedTameType
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # Marked finite-stage point correspondence for hyperbolic curves -/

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


/-- Every native finite constant stage of a hyperbolic curve has the point
correspondence prescribed by the original marked mixed isomorphism. -/
theorem exists_originalMarkedHyperbolicOpenPointStage
    (hHyp : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ +
      Nat.card (GeometricBoundaryPoint k κ c₁ j₁))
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
  have : IsNoetherian C₁ := LocallyOfFiniteType.isNoetherian c₁
  have : IsNoetherian C₂ := LocallyOfFiniteType.isNoetherian c₂
  have : TopologicalSpace.NoetherianSpace X₁ :=
    j₁.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace X₂ :=
    j₂.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : Fintype k := Fintype.ofFinite k
  have : Field.FG k := ⟨⟨Finset.univ, by rw [Finset.coe_univ, Subfield.closure_univ]⟩⟩
  let x₁ := X₁.genericExtensionMorphism Ω₁
  let x₂ := X₂.genericExtensionMorphism Ω₂
  let π₁ := tameArithmeticProjection k κ c₁ j₁ x₁
  let π₂ := tameArithmeticProjection k κ c₂ j₂ x₂
  have hℓk : IsUnit (ℓ : k) := isUnit_iff_ne_zero.mpr (by
    intro h0
    have hd : p ∣ ℓ := (CharP.cast_eq_zero_iff k p ℓ).mp h0
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right (by
      intro hp
      subst p
      exact (Fact.out : ℓ.Prime).ne_zero (zero_dvd_iff.mp hd))
    exact hℓp ((Nat.dvd_prime (Fact.out : ℓ.Prime)).mp hd |>.resolve_left hp.ne_one).symm)
  have hgtype := (tameMarked_hyperbolic_iff_and_type
    k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma Set.univ (Set.subset_univ _) ⟨ℓ, hℓ, Fact.out, hℓk⟩
    (TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ)
    (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ)).2 hHyp
  have hg : SmoothProperCurve.geometricGenus k c₁ = SmoothProperCurve.geometricGenus k c₂ :=
    congrArg Prod.fst hgtype
  have hr : Nat.card (GeometricBoundaryPoint k κ c₁ j₁) =
      Nat.card (GeometricBoundaryPoint k κ c₂ j₂) := congrArg Prod.snd hgtype
  have hgeometry : (((Set.range jE₁)ᶜ).Nonempty ∧ ((Set.range jE₂)ᶜ).Nonempty) ∨
      (IsIso jE₁ ∧ IsIso jE₂) := by
    rcases originalOpenGeometry_of_boundaryCard_eq k κ c₁ j₁ c₂ j₂ hr with h | h
    · exact Or.inl ⟨constantBaseChangeOpen_compl_nonempty k E c₁ j₁ h.1,
        constantBaseChangeOpen_compl_nonempty k E c₂ j₂ h.2⟩
    · have : IsIso j₁ := h.1
      have : IsIso j₂ := h.2
      exact Or.inr ⟨(EtaleFundamentalGroups.coefficientBaseChange_isPullback
          (originalConstantFieldCover k E).hom c₁ j₁).isIso_fst_of_isIso,
        (EtaleFundamentalGroups.coefficientBaseChange_isPullback
          (originalConstantFieldCover k E).hom c₂ j₂).isIso_fst_of_isIso⟩
  have : GeometricallyIntegral cE₁ :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.fst
      (originalConstantFieldCover k E).hom c₁))
  have : GeometricallyIntegral cE₂ :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.fst
      (originalConstantFieldCover k E).hom c₂))
  have hinj : Function.Injective (fun P => rationalPointRayFrobenius cE₁ jE₁ P) ∧
      Function.Injective (fun Q => rationalPointRayFrobenius cE₂ jE₂ Q) := by
    by_cases hpos : 0 < SmoothProperCurve.geometricGenus k c₁
    · have hgE₁ : 0 < SmoothProperCurve.geometricGenus E cE₁ := by
        rw [constantCover_geometricGenus_eq k E κ c₁]
        exact hpos
      have hgE₂ : 0 < SmoothProperCurve.geometricGenus E cE₂ := by
        rw [constantCover_geometricGenus_eq k E κ c₂, ← hg]
        exact hpos
      exact ⟨rationalPointRayFrobenius_injective_of_genus_pos cE₁ jE₁ hgE₁,
        rationalPointRayFrobenius_injective_of_genus_pos cE₂ jE₂ hgE₂⟩
    · have hzero : SmoothProperCurve.geometricGenus k c₁ = 0 := Nat.eq_zero_of_not_pos hpos
      have hr₁ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁) := by
        rw [hzero, mul_zero, zero_add] at hHyp
        exact hHyp
      have hr₂ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₂ j₂) := hr ▸ hr₁
      exact ⟨rationalPointRayFrobenius_injective cE₁ jE₁
          (constantCoverSource_boundaryDegree_gt_one k κ E c₁ j₁ hr₁),
        rationalPointRayFrobenius_injective cE₂ jE₂
          (constantCoverSource_boundaryDegree_gt_one k κ E c₂ j₂ hr₂)⟩
  obtain ⟨v, hv, _⟩ := existsUnique_constantCoverRayRationalPointEquiv_of_geometry
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ hgeometry ℓ p hℓ hℓp hinj.1 hinj.2
  let b₁ := constantCoverRationalPointOfOriginalEquiv (E := E) c₁ j₁
  let b₂ := constantCoverRationalPointOfOriginalEquiv (E := E) c₂ j₂
  let e := b₁.trans (v.trans b₂.symm)
  have he (P : T[E] ⟶ O₁) : b₂ (e P) = v (b₁ P) := b₂.apply_symm_apply _
  have hsep : Function.Injective fE₂ :=
    hinj.2.comp b₂.injective
  refine ⟨e, ?_⟩
  have hFrob (P : T[E] ⟶ O₁) : fE₂ (e P) = ρE (fE₁ P) := by
    have hval : fE₂ (e P) = rationalPointRayFrobenius cE₂ jE₂ (v (b₁ P)) :=
      congrArg (fun Q => rationalPointRayFrobenius cE₂ jE₂ Q) (he P)
    exact hval.trans (hv (b₁ P))
  exact ⟨hFrob, hsep⟩

end EtaleFundamentalGroups.Tame
