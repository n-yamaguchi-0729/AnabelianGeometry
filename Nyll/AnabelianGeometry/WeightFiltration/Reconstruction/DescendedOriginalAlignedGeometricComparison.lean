/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedOriginalGeometricComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GenericMixedArithmeticLift

/-! # The mixed and abelian comparison at aligned points -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

private theorem geometricAbelianMap_of_selectedMarking
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    (m : TameGenericMarking k K f) :
    let U := pullback (Spec.algebraMap k K) f
    let Ω := SeparableClosure X.functionField
    let _ : Algebra U.functionField Ω := m.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    ∀ (σ : Gal(K/k)) (t : fiber (x ≫ (coefficientBaseChangeIso k K f σ).hom) ≅ fiber x) z,
      geometricAbelianMap x x (coefficientBaseChangeIso k K f σ).hom t z =
        geometricAbelianGaloisAction k K X f x σ⁻¹ z := by
  intro U Ω hAlg x σ t z
  let _ : IsSepClosure U.functionField Ω := m.geometricClosure
  let _ : Algebra K Ω := m.geometricAlgebra
  let _ : Algebra k Ω := m.baseAlgebra
  let _ : IsScalarTower k K Ω := m.coefficientTower
  have hbase : (x ≫ pullback.snd (Spec.algebraMap k K) f) ≫ f = Spec.algebraMap k Ω :=
    (congrArg (· ≫ f) m.overOriginal).trans m.overBase
  exact coefficientAbelianMap_of_alignedGenericPoint k K f x rfl m.overCoefficient hbase
    (m.aligned_overGeometricProjection k K f hbase) σ t z

/-- A Cartesian projection of actual aligned geometric fibres identifies the
mixed and fully abelian geometric groups and transports the inertia action.
The action on the full abelianization is induced by the retained path along
the projection. -/
theorem exists_descendedOriginalAlignedGeometricComparison
    (sigma : Set ℕ) (k E K L : Type) [Field k] [Field E] [Field K] [Field L]
    [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    [Algebra k K] [Algebra K L] [Algebra E L]
    [IsSepClosure k K] [IsSepClosure E L]
    {C X Xₑ : Scheme} [IsIntegral C] [IsIntegral X] [IsIntegral Xₑ]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Xₑ] [QuasiSeparatedSpace Xₑ]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : X ⟶ C) [IsOpenImmersion i] (g : Xₑ ⟶ Spec (.of E)) :
    let f := i ≫ c
    let b := Spec.algebraMap k K
    let d := Spec.algebraMap E L
    let e := Spec.algebraMap K L
    let U := pullback d g
    let V := pullback b f
    let _ : IsIntegral V := originalGeometricOpen_isIntegral k K c i
    ∀ [IsIntegral U] [CompactSpace V]
      (P : U ⟶ V), IsPullback (pullback.fst d g) P e (pullback.fst b f) →
      (∀ (τ : Gal(L/E)) (σ : Gal(K/k)),
        (∀ z : K, τ (algebraMap K L z) = algebraMap K L (σ z)) →
        (coefficientBaseChangeIso E L g τ).hom ≫ P =
          P ≫ (coefficientBaseChangeIso k K f σ).hom) →
    ∀ (mₑ : TameGenericMarking E L g) (mₖ : TameGenericMarking k K f),
    let Ω := SeparableClosure Xₑ.functionField
    let Λ := SeparableClosure X.functionField
    let _ : Algebra U.functionField Ω := mₑ.fieldAlgebra
    let _ : Algebra V.functionField Λ := mₖ.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let Aₓ := TopologicalAbelianization (Aut (fiber x))
    let Aᵧ := TopologicalAbelianization (Aut (fiber y))
    ∃ (M : MixedAbelianProSigma.Quotient (G := Aut (fiber x)) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := Aut (fiber y)) sigma)
      (A : Aₓ ≃ₜ* Aᵧ) (t : fiber (x ≫ P) ≅ fiber y),
      (∀ z : Aₓ, A z = geometricAbelianMap x y P t z) ∧
      (∀ z : Aₓ, TopologicalAbelianization.congr M
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) z) =
        TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (A z)) ∧
      (∀ (τ : Gal(L/E)) (σ : Gal(K/k)),
        (∀ z : K, τ (algebraMap K L z) = algebraMap K L (σ z)) →
        ∀ z : Aₓ, A (geometricAbelianGaloisAction E L Xₑ g x τ z) =
          geometricAbelianGaloisAction k K X f y σ (A z)) ∧
      ∀ (a : U ⟶ U) (b : V ⟶ V), a ≫ P = P ≫ b →
        ∀ (s : fiber (x ≫ a) ≅ fiber x) (t : fiber (y ≫ b) ≅ fiber y),
        let da := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s)).comp
          (fundamentalGroupHom a x)
        let db := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom b y)
        ∃ z, ∀ v, M (MixedAbelianProSigma.map sigma da v) =
          z * MixedAbelianProSigma.map sigma db (M v) * z⁻¹ := by
  intro f b d e U V hIntV hIntU hCompact P hP hCompat mₑ mₖ Ω Λ hΩ hΛ x y Aₓ Aᵧ
  obtain ⟨r⟩ := nonempty_fiber_iso (x ≫ P) y
  let cK := pullback.fst b c
  let iK := coefficientModelMap b c i
  let _ : IsIntegral (pullback b c) := originalGeometricProper_isIntegral k K c
  let _ : IsProper cK := originalGeometricProper_isProper k K c
  let _ : SmoothOfRelativeDimension 1 cK :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback b c).flip inferInstance
  let _ : IsOpenImmersion iK := originalGeometricOpen_isOpenImmersion k K c i
  have hic : iK ≫ cK = pullback.fst b f := pullback.lift_fst _ _ _
  have hCart : IsPullback (pullback.fst d g) P e (iK ≫ cK) := hic.symm ▸ hP
  obtain ⟨M, A, _, hPA, hAb, hAct⟩ :=
    exists_mixedAndAbelianEquiv_constantExtension_coefficientActions
    sigma K L cK iK P (pullback.fst d g) hCart x y r
  refine ⟨M, A, r, hPA, hAb, ?_, fun a b h s t => (hAct a b h.symm s t).2⟩
  intro τ σ hComm z
  have hinv (u : K) : τ⁻¹ (algebraMap K L u) = algebraMap K L (σ⁻¹ u) := by
    apply τ.injective
    change τ (τ.symm (algebraMap K L u)) = τ (algebraMap K L (σ.symm u))
    rw [τ.apply_symm_apply, hComm, σ.apply_symm_apply]
  let F := (coefficientBaseChangeIso E L g τ⁻¹).hom
  let G := (coefficientBaseChangeIso k K f σ⁻¹).hom
  obtain ⟨s⟩ := nonempty_fiber_iso (x ≫ F) x
  obtain ⟨t⟩ := nonempty_fiber_iso (y ≫ G) y
  have hh := (hAct F G (hCompat τ⁻¹ σ⁻¹ hinv).symm s t).1 z
  change A (geometricAbelianMap x x F s z) = geometricAbelianMap y y G t (A z) at hh
  rw [geometricAbelianMap_of_selectedMarking E L g mₑ,
    geometricAbelianMap_of_selectedMarking k K f mₖ, inv_inv, inv_inv] at hh
  exact hh

end AnabelianGeometry.WeightFiltration
