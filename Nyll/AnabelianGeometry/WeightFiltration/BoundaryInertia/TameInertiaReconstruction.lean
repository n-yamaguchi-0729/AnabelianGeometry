module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameCuspMarking
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMarkedInertia
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.PointedTameGeometricProjection
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertia
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameCuspMarkingBasic
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryPlaces
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticAbelianMarked
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedBoundaryCover
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AlgebraicClosure
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # The cuspidal inertia reconstruction theorem for the original curves -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

private theorem normal_and_noetherian_of_smooth_to_field
    {K : Type} [Field K] {X : Scheme} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [Smooth f] : IsNormalIntegral X ∧ IsLocallyNoetherian X := by
  let : IsIntegrallyClosed Γ(Spec (.of K), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  exact ⟨IsNormalIntegral.of_stalks X
    (fun a => (Smooth.isDomain_and_isIntegrallyClosed_stalk f a).2),
    LocallyOfFiniteType.isLocallyNoetherian f⟩

private theorem originalGeometricOpen_normal_and_noetherian
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    {C X : Scheme} [IsIntegral X] (c : C ⟶ Spec (.of k))
    [IsProper c] [GeometricallyIntegral c] [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j] :
    let Y : Scheme := Limits.pullback (Spec.algebraMap k κ) (j ≫ c)
    IsNormalIntegral Y ∧ IsLocallyNoetherian Y := by
  intro Y
  let b := Spec.algebraMap k κ
  let cg := Limits.pullback.fst b c
  let jg := coefficientModelMap b c j
  let : Smooth cg := SmoothOfRelativeDimension.smooth 1 cg
  let d := jg ≫ cg
  let : Smooth d := inferInstanceAs (Smooth (jg ≫ cg))
  exact normal_and_noetherian_of_smooth_to_field d

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [PerfectField k] [Field.FG k]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ C₂ X₁ X₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral X₁] [IsIntegral X₂]
  [CompactSpace X₁] [CompactSpace X₂] [QuasiSeparatedSpace X₁] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁
local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂
local notation "S₁" => OriginalGeometricBoundaryPlace k κ c₁ j₁
local notation "S₂" => OriginalGeometricBoundaryPlace k κ c₂ j₂
local notation "Ω₁" => SeparableClosure (Scheme.functionField X₁)
local notation "Ω₂" => SeparableClosure (Scheme.functionField X₂)
local notation "Xg₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)
local notation "Xg₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

-- The chosen point algebras and normalization primes fix the original inertia family.
/-- Fix compatible generic markings of both curves. There is a unique (G_k)-equivariant
bijection of the original cusp points for which the induced geometric abelian isomorphism
preserves cusp inertia. -/
theorem tameMarked_existsUnique_cuspInertiaBijection
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma')
    (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁) :
    let M₁ := tameCuspMarking k κ c₁ j₁
    let M₂ := tameCuspMarking k κ c₂ j₂
    let π₁ := tameArithmeticProjection k κ c₁ j₁ M₁.arithmeticPoint
    let π₂ := tameArithmeticProjection k κ c₂ j₂ M₂.arithmeticPoint
    ∀ (Φ : TwoPrimeSet.ArithmeticQuotient sigma sigma' π₁.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' π₂.toMonoidHom.ker)
      (hΦ : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (Φ g) =
        TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g),
      let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma sigma' π₁ π₂ Φ hΦ
      let : MulAction Gal(κ/k) B₁ := geometricBoundaryAction k κ c₁ j₁
      let : MulAction Gal(κ/k) B₂ := geometricBoundaryAction k κ c₂ j₂
      ∃! τ : B₁ ≃ B₂,
        (∀ s : B₁, (TameCuspMarking.inertia k κ c₁ j₁ M₁ sigma' s : Subgroup _).map
          Φab.toMonoidHom = (TameCuspMarking.inertia k κ c₂ j₂ M₂ sigma' (τ s) : Subgroup _)) ∧
        ∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s := by
  intro M₁ M₂ π₁ π₂ Φ hΦ Φab act₁ act₂
  let : GeometricallyIntegral (j₁ ≫ c₁) := GeometricallyIntegral.comp_of_isOpenImmersion j₁ c₁
  let : GeometricallyIntegral (j₂ ≫ c₂) := GeometricallyIntegral.comp_of_isOpenImmersion j₂ c₂
  let : GeometricallyConnected (j₁ ≫ c₁) := GeometricallyIrreducible.geometricallyConnected _
  let : GeometricallyConnected (j₂ ≫ c₂) := GeometricallyIrreducible.geometricallyConnected _
  let : QuasiCompact (j₁ ≫ c₁) := (quasiCompact_iff_compactSpace (j₁ ≫ c₁)).mpr inferInstance
  let : QuasiCompact (j₂ ≫ c₂) := (quasiCompact_iff_compactSpace (j₂ ≫ c₂)).mpr inferInstance
  let : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  let : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  obtain ⟨hNorm₁, hNoeth₁⟩ := normal_and_noetherian_of_smooth_to_field (j₁ ≫ c₁)
  obtain ⟨hNorm₂, hNoeth₂⟩ := normal_and_noetherian_of_smooth_to_field (j₂ ≫ c₂)
  let : IsNormalIntegral X₁ := hNorm₁
  let : IsNormalIntegral X₂ := hNorm₂
  let : IsLocallyNoetherian X₁ := hNoeth₁
  let : IsLocallyNoetherian X₂ := hNoeth₂
  have hXg₁ := originalGeometricOpen_normal_and_noetherian k κ c₁ j₁
  let : IsNormalIntegral Xg₁ := hXg₁.1
  have hXg₂ := originalGeometricOpen_normal_and_noetherian k κ c₂ j₂
  let : IsNormalIntegral Xg₂ := hXg₂.1
  let : IsLocallyNoetherian Xg₁ := hXg₁.2
  let : IsLocallyNoetherian Xg₂ := hXg₂.2
  let K₁ := originalGeometricOpenPairModel k κ c₁ j₁
  let K₂ := originalGeometricOpenPairModel k κ c₂ j₂
  let : IsCurveOver κ (Xg₁).functionField :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      K₁.toBase K₁.ffEquiv K₁.ffEquiv_algebraMap
  let : IsCurveOver κ (Xg₂).functionField :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      K₂.toBase K₂.ffEquiv K₂.ffEquiv_algebraMap
  let : Algebra k Ω₁ := M₁.baseAlgebra
  let : Algebra k Ω₂ := M₂.baseAlgebra
  let : Algebra κ Ω₁ := M₁.geometricAlgebra
  let : Algebra κ Ω₂ := M₂.geometricAlgebra
  let : IsScalarTower k κ Ω₁ := M₁.coefficientTower
  let : IsScalarTower k κ Ω₂ := M₂.coefficientTower
  let : Algebra (Xg₁).functionField Ω₁ := M₁.fieldAlgebra
  let : Algebra (Xg₂).functionField Ω₂ := M₂.fieldAlgebra
  let : IsSepClosure (Xg₁).functionField Ω₁ := M₁.geometricClosure
  let : IsSepClosure (Xg₂).functionField Ω₂ := M₂.geometricClosure
  let : ∀ s : S₁, Algebra s.val.toValuationSubring Ω₁ := M₁.placeAlgebra
  let : ∀ s : S₂, Algebra s.val.toValuationSubring Ω₂ := M₂.placeAlgebra
  let : ∀ s : S₁, IsScalarTower s.val.toValuationSubring (Xg₁).functionField Ω₁ := M₁.placeTower
  let : ∀ s : S₂, IsScalarTower s.val.toValuationSubring (Xg₂).functionField Ω₂ := M₂.placeTower
  let : ∀ s : S₁, IsScalarTower κ s.val.toValuationSubring Ω₁ := M₁.constantTower
  let : ∀ s : S₂, IsScalarTower κ s.val.toValuationSubring Ω₂ := M₂.constantTower
  let : ∀ s, (M₁.prime s).IsMaximal := M₁.primeMaximal
  let : ∀ s, (M₂.prime s).IsMaximal := M₂.primeMaximal
  have hb₁ := (congrArg (fun x => x ≫ j₁ ≫ c₁) M₁.arithmeticPoint_eq).trans M₁.overBase
  have hb₂ := (congrArg (fun x => x ≫ j₂ ≫ c₂) M₂.arithmeticPoint_eq).trans M₂.overBase
  have ha₁ : fieldFiberExtensionIso k κ Ω₁ ≪≫ (eqToIso (congrArg fiber hb₁)).symm =
      ((nonempty_fiber_iso (M₁.arithmeticPoint ≫ j₁ ≫ c₁) (ξ k κ)).some).symm :=
    fieldFiberExtensionIso_aligned_of_eq k κ Ω₁
      (congrArg (· ≫ j₁ ≫ c₁) M₁.arithmeticPoint_eq.symm) M₁.overBase hb₁ M₁.aligned
  have ha₂ : fieldFiberExtensionIso k κ Ω₂ ≪≫ (eqToIso (congrArg fiber hb₂)).symm =
      ((nonempty_fiber_iso (M₂.arithmeticPoint ≫ j₂ ≫ c₂) (ξ k κ)).some).symm :=
    fieldFiberExtensionIso_aligned_of_eq k κ Ω₂
      (congrArg (· ≫ j₂ ≫ c₂) M₂.arithmeticPoint_eq.symm) M₂.overBase hb₂ M₂.aligned
  exact tameMarked_existsUnique_boundaryEquiv_preserving_inertia k κ c₁ c₂ j₁ j₂
    M₁.prime M₂.prime sigma sigma' hsub hprime hr M₁.arithmeticPoint_eq M₂.arithmeticPoint_eq
    M₁.overCoefficient M₂.overCoefficient hb₁ hb₂ ha₁ ha₂ Φ hΦ

/-- The original cusp reconstruction at specified literal arithmetic points.
The pointed geometric projection and every normalization prime are those of
the original markings. Equality of points is used only to transport the same
input isomorphism, so no additional basepoint path is chosen. -/
theorem tameMarked_existsUnique_pointed_cuspInertiaBijection
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma')
    (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁) :
    let M₁ := tameCuspMarking k κ c₁ j₁
    let M₂ := tameCuspMarking k κ c₂ j₂
    let _ : Algebra (Xg₁).functionField Ω₁ := M₁.fieldAlgebra
    let _ : Algebra (Xg₂).functionField Ω₂ := M₂.fieldAlgebra
    let _ : IsSepClosure (Xg₁).functionField Ω₁ := M₁.geometricClosure
    let _ : IsSepClosure (Xg₂).functionField Ω₂ := M₂.geometricClosure
    let _ : ∀ s : S₁, Algebra s.val.toValuationSubring Ω₁ := M₁.placeAlgebra
    let _ : ∀ s : S₂, Algebra s.val.toValuationSubring Ω₂ := M₂.placeAlgebra
    let _ : ∀ s : S₁, IsScalarTower s.val.toValuationSubring
      (Xg₁).functionField Ω₁ := M₁.placeTower
    let _ : ∀ s : S₂, IsScalarTower s.val.toValuationSubring
      (Xg₂).functionField Ω₂ := M₂.placeTower
    let y₁ := (Xg₁).genericExtensionMorphism Ω₁
    let y₂ := (Xg₂).genericExtensionMorphism Ω₂
    ∀ (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)
      (hx₁ : y₁ ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁) = x₁)
      (hx₂ : y₂ ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂) = x₂),
    let π₁ := tameArithmeticProjection k κ c₁ j₁ x₁
    let π₂ := tameArithmeticProjection k κ c₂ j₂ x₂
    let δ₁ := pointedGeometricTameArithmeticProjection k κ c₁ j₁ y₁ x₁ hx₁
    let δ₂ := pointedGeometricTameArithmeticProjection k κ c₂ j₂ y₂ x₂ hx₂
    let I₁ := fun s : B₁ => (genericPlaceInertia (Xg₁)
      (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val
      (M₁.prime (originalGeometricBoundaryEquiv k κ c₁ j₁ s))).map
        ((AbelianProSigmaQuotient.mk sigma' π₁.toMonoidHom.ker).comp δ₁).toMonoidHom
    let I₂ := fun s : B₂ => (genericPlaceInertia (Xg₂)
      (originalGeometricBoundaryEquiv k κ c₂ j₂ s).val
      (M₂.prime (originalGeometricBoundaryEquiv k κ c₂ j₂ s))).map
        ((AbelianProSigmaQuotient.mk sigma' π₂.toMonoidHom.ker).comp δ₂).toMonoidHom
    ∀ (Φ : TwoPrimeSet.ArithmeticQuotient sigma sigma' π₁.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' π₂.toMonoidHom.ker)
      (hΦ : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (Φ g) =
        TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g),
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma sigma' π₁ π₂ Φ hΦ
    let _ : MulAction Gal(κ/k) B₁ := geometricBoundaryAction k κ c₁ j₁
    let _ : MulAction Gal(κ/k) B₂ := geometricBoundaryAction k κ c₂ j₂
    ∃! τ : B₁ ≃ B₂,
      (∀ s, (I₁ s).map Φab.toMonoidHom = I₂ (τ s)) ∧
      ∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s := by
  intro M₁ M₂ fieldAlgebra₁ fieldAlgebra₂ closure₁ closure₂ placeAlgebra₁ placeAlgebra₂
    placeTower₁ placeTower₂ y₁ y₂ x₁ x₂ hx₁ hx₂
  subst x₁ x₂
  intro π₁ π₂ δ₁ δ₂ I₁ I₂ Φ hΦ Φab action₁ action₂
  exact tameMarked_existsUnique_cuspInertiaBijection
    k κ c₁ c₂ j₁ j₂ sigma sigma' hsub hprime hr Φ hΦ

end EtaleFundamentalGroups.Tame
