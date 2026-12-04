module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPRank
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameMarkedGeometricMixed
public import Nyll.AnabelianGeometry.WeightFiltration.TameMixedTypeRecovery
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison

/-! # Type comparison in the original tame arithmetic groups -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits
open AnabelianGeometry.FiniteField
open EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral

local instance markedType_openNormal_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (H : OpenNormalSubgroup G) : CompactSpace H.toSubgroup :=
  isCompact_iff_compactSpace.mp H.toOpenSubgroup.isClosed.isCompact

private theorem smallBoundary_etale_rank
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (M : CurveModel K F)
    (hg : 1 ≤ genusFF K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (i : X ⟶ M.C) [IsOpenImmersion i] (hr : Nat.card (M.openBoundaryPlaces i) ≤ 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    (H : OpenNormalSubgroup (π₁ᵉᵗ(y))) (hH : H.toSubgroup.index = p) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p H.toSubgroup)) =
      if Nat.card (M.openBoundaryPlaces i) = 0 then
        2 + 2 * p * (genusFF K F - 1)
      else 1 + p * (2 * genusFF K F - 1) := by
  by_cases hz : Nat.card (M.openBoundaryPlaces i) = 0
  · rw [ite_eq_left hz]
    exact zero_boundary_openNormal_index_prime_finrank M hg i hz y p hp H hH
  · rw [ite_eq_right hz]
    have h1 : Nat.card (M.openBoundaryPlaces i) = 1 := by omega
    obtain ⟨ε⟩ := M.nonempty_rationalPoint
    exact one_boundary_openNormal_index_prime_finrank M ε hg i
      i.denseRange_of_isOpenImmersion h1 p hp y H hH

section OneCurve

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    [ConnectedSpace (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "z" => y ≫ pullback.snd (Spec.algebraMap k κ) (j ≫ c)
local notation "πt" => tameArithmeticProjection k κ c j z
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt)
local notation "Y" => (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "q₀" => geometricTameArithmeticProjection k κ c j y

private theorem exists_geometricMixed_primeCharacter
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F)
    [IsIntegral Y] [CompactSpace Y]
    (i : Y ⟶ M.C) [IsOpenImmersion i] (hg : 1 ≤ genusFF κ F)
    (sigma sigma' : Set ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma')
    (hpk : IsUnit (p : k)) :
    ∃ χ : TwoPrimeSet.Quotient (G := D) sigma sigma' →ₜ* ULift.{1} (Multiplicative (ZMod p)),
      Function.Surjective χ := by
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have hpκ : IsUnit (p : κ) := by simpa only [map_natCast] using hpk.map (algebraMap k κ)
  obtain ⟨χ, hχ⟩ := GeometricFundamentalGroup.exists_surjective_prime_character_abelianProP_curve
    M i p hpκ y hg
  let E := TwoPrimeSet.primaryCongr p (geometricFundamentalGroupKernelEquiv k κ U (j ≫ c) y)
  let T := tameArithmeticGeometricPrimaryEquiv k κ c j z p hpk
  let Z := ULift.{1} (Multiplicative (ZMod p))
  let up : Multiplicative (ZMod p) →ₜ* Z :=
    { toFun := ULift.up
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_uliftUp }
  let ψ := up.comp (χ.comp (ContinuousMonoidHom.toContinuousMonoidHom (E.trans T).symm))
  let f := ψ.comp (AbelianProPQuotient.mk p D)
  have hup : Function.Surjective up := fun t => ⟨t.down, ULift.up_down t⟩
  have hf : Function.Surjective f :=
    (hup.comp (hχ.comp (E.trans T).symm.surjective)).comp (AbelianProPQuotient.surjective_mk p D)
  have hk : TwoPrimeSet.kernel sigma sigma' D ≤ f.toMonoidHom.ker := by
    intro g h
    have h' : AbelianProPQuotient.mk p D g = 1 :=
      TwoPrimeSet.mixedKernel_le_primaryKernel sigma sigma' p hp D h
    change ψ (AbelianProPQuotient.mk p D g) = 1
    rw [h', map_one]
  let χ' : TwoPrimeSet.Quotient (G := D) sigma sigma' →ₜ* Z := QuotientGroup.liftₜ _ f hk
  refine ⟨χ', fun a => ?_⟩
  obtain ⟨g, hg'⟩ := hf a
  exact ⟨TwoPrimeSet.mk sigma sigma' g, hg'⟩

private theorem geometricCharacterKernel_rank
    (p : ℕ) [Fact p.Prime] (hpk : IsUnit (p : k))
    (χ : D →ₜ* ULift.{1} (Multiplicative (ZMod p))) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p (χ.comp q₀).toMonoidHom.ker)) =
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p χ.toMonoidHom.ker)) := by
  have hc := ContinuousMonoidHom.isClosed_ker χ
  let : CompactSpace χ.toMonoidHom.ker := hc.isClosedEmbedding_subtypeVal.compactSpace
  let : CompactSpace (χ.comp q₀).toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker (χ.comp q₀)).isClosedEmbedding_subtypeVal.compactSpace
  exact primaryEquiv_finrank p
    (geometricTameArithmeticPreimagePrimaryEquiv k κ c j y p hpk χ.toMonoidHom.ker hc)

end OneCurve

section TwoCurves

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local notation "b" => Spec.algebraMap k κ
local notation "Y₁" => (pullback b (j₁ ≫ c₁) : Scheme)
local notation "Y₂" => (pullback b (j₂ ≫ c₂) : Scheme)

variable [IsIntegral (pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)]
    [IsIntegral (pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)]
    [CompactSpace (pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)]
    [CompactSpace (pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (y₁ : Spec (.of Ω₁) ⟶ pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
    (y₂ : Spec (.of Ω₂) ⟶ pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))
    {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra κ F₁] [Algebra κ F₂]
    [IsCurveOver κ F₁] [IsCurveOver κ F₂] [Algebra.EssFiniteType κ F₁] [Algebra.EssFiniteType κ F₂]
    (M₁ : CurveModel κ F₁) (M₂ : CurveModel κ F₂)
    (i₁ : pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) ⟶ M₁.C)
    (i₂ : pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) ⟶ M₂.C)
    [IsOpenImmersion i₁] [IsOpenImmersion i₂]

local notation "z₁" => y₁ ≫ pullback.snd b (j₁ ≫ c₁)
local notation "z₂" => y₂ ≫ pullback.snd b (j₂ ≫ c₂)
local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ z₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ z₂
local notation "D₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)
local notation "D₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)
local notation "q₁" => geometricTameArithmeticProjection k κ c₁ j₁ y₁
local notation "q₂" => geometricTameArithmeticProjection k κ c₂ j₂ y₂
local notation "r₁" => Nat.card (M₁.openBoundaryPlaces i₁)
local notation "r₂" => Nat.card (M₂.openBoundaryPlaces i₂)
local notation "g₁" => genusFF κ F₁
local notation "g₂" => genusFF κ F₂

private theorem geometricMixed_boundaryCard_eq
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime]
    (hp : p ∈ sigma) (hpk : IsUnit (p : k))
    (e : TwoPrimeSet.Quotient (G := D₁) sigma sigma' ≃ₜ*
      TwoPrimeSet.Quotient (G := D₂) sigma sigma')
    (hg : g₁ = g₂) (hg₁ : 1 ≤ g₁) (hr : r₁ - 1 = r₂ - 1) : r₁ = r₂ := by
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  by_contra hne
  have hr₁ : r₁ ≤ 1 := by omega
  have hr₂ : r₂ ≤ 1 := by omega
  have hg₂ : 1 ≤ g₂ := hg ▸ hg₁
  have hpκ : IsUnit (p : κ) := by simpa only [map_natCast] using hpk.map (algebraMap k κ)
  obtain ⟨χ, hχ⟩ := exists_geometricMixed_primeCharacter k κ c₁ j₁ y₁ M₁ i₁ hg₁
    sigma sigma' p (hsub hp) hpk
  let ψ := χ.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  let φ₁ := χ.comp (TwoPrimeSet.mk (G := D₁) sigma sigma')
  let φ₂ := ψ.comp (TwoPrimeSet.mk (G := D₂) sigma sigma')
  let H₁ := ProC.OpenNormalSubgroup.ker (φ₁.comp q₁)
  let H₂ := ProC.OpenNormalSubgroup.ker (φ₂.comp q₂)
  have h₁ : H₁.toSubgroup.index = p :=
    index_prime_character_kernel p (φ₁.comp q₁)
      ((hχ.comp (TwoPrimeSet.surjective_mk sigma sigma')).comp
        (geometricTameArithmeticProjection_surjective k κ c₁ j₁ y₁))
  have h₂ : H₂.toSubgroup.index = p :=
    index_prime_character_kernel p (φ₂.comp q₂)
      (((hχ.comp e.symm.surjective).comp (TwoPrimeSet.surjective_mk sigma sigma')).comp
        (geometricTameArithmeticProjection_surjective k κ c₂ j₂ y₂))
  have hR : Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p H₁.toSubgroup)) =
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p H₂.toSubgroup)) :=
    (geometricCharacterKernel_rank k κ c₁ j₁ y₁ p hpk φ₁).trans
      ((primeCover_primary_finrank_eq_of_equiv sigma sigma' hsub p hp e χ hχ).trans
        (geometricCharacterKernel_rank k κ c₂ j₂ y₂ p hpk φ₂).symm)
  rw [smallBoundary_etale_rank M₁ hg₁ i₁ hr₁ y₁ p hpκ H₁ h₁,
    smallBoundary_etale_rank M₂ hg₂ i₂ hr₂ y₂ p hpκ H₂ h₂, ← hg] at hR
  have hd := cyclic_type_test_ranks_ne p g₁ hg₁
  by_cases hz : r₁ = 0
  · have hz₂ : r₂ ≠ 0 := by omega
    rw [ite_eq_left hz, ite_eq_right hz₂] at hR
    exact hd hR
  · have hz₂ : r₂ = 0 := by omega
    rw [ite_eq_right hz, ite_eq_left hz₂] at hR
    exact hd hR.symm

end TwoCurves

section OriginalCurves

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]

local notation "b" => Spec.algebraMap k κ

omit [IsAlgClosure k κ] [IsSepClosure k κ] in
private theorem geometricOpen_integral
    {C U : Scheme} [IsIntegral U] (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] : IsIntegral (pullback b (j ≫ c) : Scheme) := by
  let : Surjective (j ≫ c) := ⟨fun t => ⟨Nonempty.some inferInstance, Subsingleton.elim _ t⟩⟩
  let : GeometricallyIntegral (j ≫ c) := GeometricallyIntegral.comp_of_isOpenImmersion j c
  exact GeometricallyIntegral.geometrically_isIntegral (f := j ≫ c) b
    (pullback.snd b (j ≫ c)) (pullback.fst b (j ≫ c))
    (CategoryTheory.IsPullback.of_hasPullback b (j ≫ c)).flip

omit [IsSepClosure k κ] in
private theorem geometricBoundary_card_eq_model
    {C U : Scheme} (c : C ⟶ Spec (.of k)) [IsProper c] [GeometricallyIntegral c]
    [SmoothOfRelativeDimension 1 c] (j : U ⟶ C) :
    let Cbar : Scheme := pullback c b
    let cbar : Cbar ⟶ Spec (.of κ) := pullback.snd c b
    let _ : Algebra κ Cbar.functionField := (baseToFunctionField cbar).toAlgebra
    let M := CurveModel.ofSmoothProperCurve cbar
    Nat.card (GeometricBoundaryPoint k κ c j) =
      Nat.card (M.openBoundaryPlaces (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom)) := by
  intro Cbar cbar a M
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  let I := pullbackSymmetry b c
  let J := coefficientModelMap b c j
  let C' : Scheme := pullback b c
  let c' : C' ⟶ Spec (.of κ) := pullback.fst b c
  let : IsIntegral C' := IsIntegral.of_isIso (pullbackSymmetry c b).hom
  let : Algebra κ C'.functionField := (baseToFunctionField c').toAlgebra
  let M' := CurveModel.ofSmoothProperCurve c'
  let e := (CurveModel.closedPointsEquivOfIso I).symm
  let E := M'.placeEquiv.symm.trans (e.trans M.placeEquiv)
  refine (Nat.card_congr (FiniteField.geometricBoundaryPointEquiv_baseChangeBoundaryPlaces
    k κ c j)).trans (Nat.card_congr (E.subtypeEquiv ?_))
  intro v
  have h := M.placeEquiv.symm_apply_apply (e (M'.placeEquiv.symm v))
  change (M'.placeEquiv.symm v).val ∉ Set.range J ↔
    (M.placeEquiv.symm (M.placeEquiv (e (M'.placeEquiv.symm v)))).val ∉ Set.range (J ≫ I.hom)
  rw [h]
  apply not_congr
  change (M'.placeEquiv.symm v).val ∈ Set.range J ↔
    I.hom (M'.placeEquiv.symm v).val ∈ Set.range (J ≫ I.hom)
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, congrArg I.hom hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, I.hom.homeomorph.injective hu⟩

/-- The arithmetic marked mixed isomorphism distinguishes the zero and one
boundary cases and recovers the hyperbolic type once the first-layer weights
supply the genus and truncated boundary count. -/
theorem tameMarked_hyperbolic_iff_and_type_of_truncated_boundary
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ U₁) (x₂ : Spec (.of Ω₂) ⟶ U₂)
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime]
    (hp : p ∈ sigma) (hpk : IsUnit (p : k)) :
    let π₁ := tameArithmeticProjection k κ c₁ j₁ x₁
    let π₂ := tameArithmeticProjection k κ c₂ j₂ x₂
    ∀ (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' π₁.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' π₂.toMonoidHom.ker)
      (_he : ∀ a, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (e a) =
        TwoPrimeSet.arithmeticProjection sigma sigma' π₁ a),
      let g₁ := geometricGenus k c₁
      let g₂ := geometricGenus k c₂
      let r₁ := Nat.card (GeometricBoundaryPoint k κ c₁ j₁)
      let r₂ := Nat.card (GeometricBoundaryPoint k κ c₂ j₂)
      g₁ = g₂ → r₁ - 1 = r₂ - 1 →
        ((2 < 2 * g₁ + r₁) ↔ (2 < 2 * g₂ + r₂)) ∧
          (2 < 2 * g₁ + r₁ → g₁ = g₂ ∧ r₁ = r₂) := by
  intro π₁ π₂ e he g₁ g₂ r₁ r₂ hg hr
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  by_cases hg₁ : 1 ≤ g₁
  · let Y₁ : Scheme := pullback b (j₁ ≫ c₁)
    let Y₂ : Scheme := pullback b (j₂ ≫ c₂)
    let : IsIntegral Y₁ := geometricOpen_integral k κ c₁ j₁
    let : IsIntegral Y₂ := geometricOpen_integral k κ c₂ j₂
    let : CompactSpace Y₁ := inferInstance
    let : CompactSpace Y₂ := inferInstance
    let : Surjective (j₁ ≫ c₁) :=
      ⟨fun t => ⟨Nonempty.some inferInstance, Subsingleton.elim _ t⟩⟩
    let : Surjective (j₂ ≫ c₂) :=
      ⟨fun t => ⟨Nonempty.some inferInstance, Subsingleton.elim _ t⟩⟩
    let : GeometricallyIntegral (j₁ ≫ c₁) := GeometricallyIntegral.comp_of_isOpenImmersion j₁ c₁
    let : GeometricallyIntegral (j₂ ≫ c₂) := GeometricallyIntegral.comp_of_isOpenImmersion j₂ c₂
    let : GeometricallyConnected (j₁ ≫ c₁) :=
      GeometricallyIrreducible.geometricallyConnected (j₁ ≫ c₁)
    let : GeometricallyConnected (j₂ ≫ c₂) :=
      GeometricallyIrreducible.geometricallyConnected (j₂ ≫ c₂)
    let y₁ := Y₁.genericExtensionMorphism (SeparableClosure Y₁.functionField)
    let y₂ := Y₂.genericExtensionMorphism (SeparableClosure Y₂.functionField)
    let z₁ := y₁ ≫ pullback.snd b (j₁ ≫ c₁)
    let z₂ := y₂ ≫ pullback.snd b (j₂ ≫ c₂)
    let q₁ := tameArithmeticProjection k κ c₁ j₁ z₁
    let q₂ := tameArithmeticProjection k κ c₂ j₂ z₂
    obtain ⟨T₁, hT₁⟩ := exists_tameArithmeticPreservingBasepointEquiv k κ c₁ j₁ x₁ z₁
    obtain ⟨T₂, hT₂⟩ := exists_tameArithmeticPreservingBasepointEquiv k κ c₂ j₂ x₂ z₂
    let B₁ := TwoPrimeSet.arithmeticCongr sigma sigma' π₁ q₁ T₁ hT₁
    let B₂ := TwoPrimeSet.arithmeticCongr sigma sigma' π₂ q₂ T₂ hT₂
    let E := B₁.symm.trans (e.trans B₂)
    have hE (a : TwoPrimeSet.ArithmeticQuotient sigma sigma' q₁.toMonoidHom.ker) :
        TwoPrimeSet.arithmeticProjection sigma sigma' q₂ (E a) =
          TwoPrimeSet.arithmeticProjection sigma sigma' q₁ a := by
      change TwoPrimeSet.arithmeticProjection sigma sigma' q₂ (B₂ (e (B₁.symm a))) = _
      rw [TwoPrimeSet.arithmeticCongr_over_base, he,
        ← TwoPrimeSet.arithmeticCongr_over_base sigma sigma' π₁ q₁ T₁ hT₁, B₁.apply_symm_apply]
    let A := TwoPrimeSet.geometricEquivOfMarked sigma sigma' q₁ q₂ E hE
    let Cbar₁ : Scheme := pullback c₁ b
    let Cbar₂ : Scheme := pullback c₂ b
    let cbar₁ : Cbar₁ ⟶ Spec (.of κ) := pullback.snd c₁ b
    let cbar₂ : Cbar₂ ⟶ Spec (.of κ) := pullback.snd c₂ b
    let : Algebra κ Cbar₁.functionField := (baseToFunctionField cbar₁).toAlgebra
    let : Algebra κ Cbar₂.functionField := (baseToFunctionField cbar₂).toAlgebra
    let M₁ := CurveModel.ofSmoothProperCurve cbar₁
    let M₂ := CurveModel.ofSmoothProperCurve cbar₂
    let i₁ := coefficientModelMap b c₁ j₁ ≫ (pullbackSymmetry b c₁).hom
    let i₂ := coefficientModelMap b c₂ j₂ ≫ (pullbackSymmetry b c₂).hom
    let : IsOpenImmersion (coefficientModelMap b c₁ j₁) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := (show MorphismProperty Scheme from @IsOpenImmersion))
        (coefficientBaseChange_isPullback b c₁ j₁).flip inferInstance
    let : IsOpenImmersion (coefficientModelMap b c₂ j₂) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := (show MorphismProperty Scheme from @IsOpenImmersion))
        (coefficientBaseChange_isPullback b c₂ j₂).flip inferInstance
    let : IsOpenImmersion (show Y₁ ⟶ M₁.C from i₁) :=
      IsOpenImmersion.comp (coefficientModelMap b c₁ j₁) (pullbackSymmetry b c₁).hom
    let : IsOpenImmersion (show Y₂ ⟶ M₂.C from i₂) :=
      IsOpenImmersion.comp (coefficientModelMap b c₂ j₂) (pullbackSymmetry b c₂).hom
    let : IsCurveOver κ Cbar₁.functionField :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cbar₁
        (RingEquiv.refl _) (fun _ => rfl)
    let : IsCurveOver κ Cbar₂.functionField :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cbar₂
        (RingEquiv.refl _) (fun _ => rfl)
    let : Algebra.EssFiniteType κ Cbar₁.functionField := essFiniteType_functionField cbar₁
    let : Algebra.EssFiniteType κ Cbar₂.functionField := essFiniteType_functionField cbar₂
    have hG₁ : g₁ = genusFF κ Cbar₁.functionField := geometricGenus_eq_genusFF_baseChange k c₁ κ
    have hG₂ : g₂ = genusFF κ Cbar₂.functionField := geometricGenus_eq_genusFF_baseChange k c₂ κ
    have hB₁ : r₁ = Nat.card (M₁.openBoundaryPlaces i₁) := geometricBoundary_card_eq_model k κ c₁ j₁
    have hB₂ : r₂ = Nat.card (M₂.openBoundaryPlaces i₂) := geometricBoundary_card_eq_model k κ c₂ j₂
    have hB := geometricMixed_boundaryCard_eq k κ c₁ c₂ j₁ j₂ y₁ y₂ M₁ M₂ i₁ i₂
      sigma sigma' hsub p hp hpk A (hG₁.symm.trans (hg.trans hG₂)) (hG₁ ▸ hg₁) (by
        rw [← hB₁, ← hB₂]; exact hr)
    have heq := hB₁.trans (hB.trans hB₂.symm)
    exact ⟨by rw [hg, heq], fun _ => ⟨hg, heq⟩⟩
  · have h₁ : g₁ = 0 := by omega
    have h₂ : g₂ = 0 := hg.symm.trans h₁
    constructor
    · rw [h₁, h₂]
      omega
    · intro h
      refine ⟨hg, ?_⟩
      rw [h₁] at h
      omega

end OriginalCurves

end AnabelianGeometry.WeightFiltration
