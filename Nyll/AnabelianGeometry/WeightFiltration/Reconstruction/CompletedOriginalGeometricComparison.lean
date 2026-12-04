/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveConstantMixed
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeCoefficientSpecialization

/-! # The original and completed geometric groups with their coefficient actions -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

/-- The comparison between the actual completed and original geometric
fibres, retaining their projection and arithmetic inertia actions. -/
theorem exists_completedOriginalGeometricComparison
    (sigma : Set ℕ) (k E K L : Type) [Field k] [Field E] [Field K] [Field L]
    [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    [Algebra k E] [Algebra k K] [Algebra K L] [Algebra E L]
    [IsSepClosure k K] [IsSepClosure E L]
    (h : (algebraMap E L).comp (algebraMap k E) =
      (algebraMap K L).comp (algebraMap k K))
    {C X : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : X ⟶ C) [IsOpenImmersion i] :
    let f := i ≫ c
    let a := Spec.algebraMap k E
    let b := Spec.algebraMap k K
    let d := Spec.algebraMap E L
    let g := Spec.algebraMap K L
    let Xₑ := Limits.pullback a f
    let fE := Limits.pullback.fst a f
    let U := Limits.pullback d fE
    let V := Limits.pullback b f
    ∀ [ConnectedSpace U] [ConnectedSpace V] [CompactSpace V]
      [CompactSpace Xₑ] [QuasiSeparatedSpace Xₑ]
      {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
      (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V),
    let AX := TopologicalAbelianization (Aut (fiber x))
    let AY := TopologicalAbelianization (Aut (fiber y))
    (∀ (τ : Gal(L/E)) (t : fiber (x ≫ (coefficientBaseChangeIso E L fE τ).hom) ≅ fiber x)
      (z : AX), geometricAbelianMap x x (coefficientBaseChangeIso E L fE τ).hom t z =
        geometricAbelianGaloisAction E L Xₑ fE x τ⁻¹ z) →
    (∀ (σ : Gal(K/k)) (t : fiber (y ≫ (coefficientBaseChangeIso k K f σ).hom) ≅ fiber y)
      (z : AY), geometricAbelianMap y y (coefficientBaseChangeIso k K f σ).hom t z =
        geometricAbelianGaloisAction k K X f y σ⁻¹ z) →
    ∃ (P : U ⟶ V) (r : fiber (x ≫ P) ≅ fiber y)
      (M : MixedAbelianProSigma.Quotient (G := Aut (fiber x)) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := Aut (fiber y)) sigma)
      (A : AX ≃ₜ* AY),
      IsPullback (Limits.pullback.fst d fE) P g (Limits.pullback.fst b f) ∧
      P ≫ Limits.pullback.snd b f = Limits.pullback.snd d fE ≫ Limits.pullback.snd a f ∧
      (∀ z : AX, A z = geometricAbelianMap x y P r z) ∧
      (∀ z : AX, TopologicalAbelianization.congr M
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) z) =
        TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (A z)) ∧
      (∀ (τ : Gal(L/E)) (σ : Gal(K/k)),
        (∀ z : K, τ (algebraMap K L z) = algebraMap K L (σ z)) →
        ∀ z : AX, A (geometricAbelianGaloisAction E L Xₑ fE x τ z) =
          geometricAbelianGaloisAction k K X f y σ (A z)) ∧
      ∀ (a' : U ⟶ U) (b' : V ⟶ V), P ≫ b' = a' ≫ P →
        ∀ (sa : fiber (x ≫ a') ≅ fiber x) (sb : fiber (y ≫ b') ≅ fiber y),
        let da := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut sa)).comp
          (fundamentalGroupHom a' x)
        let db := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut sb)).comp
          (fundamentalGroupHom b' y)
        ∃ z, ∀ v, M (MixedAbelianProSigma.map sigma da v) =
          z * MixedAbelianProSigma.map sigma db (M v) * z⁻¹ := by
  intro f a b d g Xₑ fE U V hU hV hVComp hEComp hEQ Ω Λ hΩField hΩ hΛField hΛ x y AX AY hX hY
  have hbase : d ≫ a = g ≫ b := by
    change Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k E)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]
  obtain ⟨P, hP, hPr, _⟩ := exists_commonCoefficientFibrePullback b a f g d hbase
  obtain ⟨r⟩ := nonempty_fiber_iso (x ≫ P) y
  let cK := Limits.pullback.fst b c
  let iK := coefficientModelMap b c i
  let _ : IsIntegral (Limits.pullback b c) := originalGeometricProper_isIntegral k K c
  let _ : IsIntegral V := originalGeometricOpen_isIntegral k K c i
  let _ : IsProper cK := originalGeometricProper_isProper k K c
  let _ : SmoothOfRelativeDimension 1 cK :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback b c).flip ‹SmoothOfRelativeDimension 1 c›
  let _ : IsOpenImmersion iK := originalGeometricOpen_isOpenImmersion k K c i
  have hic : iK ≫ cK = Limits.pullback.fst b f := Limits.pullback.lift_fst _ _ _
  have hCart : IsPullback (Limits.pullback.fst d fE) P g (iK ≫ cK) := by
    rw [hic]
    exact hP
  obtain ⟨M, A, _, hA, hAb, hAct⟩ :=
    exists_mixedAndAbelianEquiv_constantExtension_coefficientActions
      sigma K L cK iK P (Limits.pullback.fst d fE) hCart x y r
  have hA' (z : AX) : A z = geometricAbelianMap x y P r z := hA z
  refine ⟨P, r, M, A, hP, hPr, hA', hAb, ?_, ?_⟩
  · intro τ σ hcomm z
    have hinv (u : K) : τ⁻¹ (algebraMap K L u) = algebraMap K L (σ⁻¹ u) := by
      apply τ.injective
      change τ (τ.symm (algebraMap K L u)) = τ (algebraMap K L (σ.symm u))
      rw [τ.apply_symm_apply, hcomm, σ.apply_symm_apply]
    let F := (coefficientBaseChangeIso E L fE τ⁻¹).hom
    let G := (coefficientBaseChangeIso k K f σ⁻¹).hom
    have hsq : F ≫ P = P ≫ G :=
      completedGeometricFibre_inertia_natural k E K L f P hP.w.symm hPr σ⁻¹ τ⁻¹ hinv
    obtain ⟨s⟩ := nonempty_fiber_iso (x ≫ F) x
    obtain ⟨t⟩ := nonempty_fiber_iso (y ≫ G) y
    have hh := (hAct F G hsq.symm s t).1 z
    change A (geometricAbelianMap x x F s z) = geometricAbelianMap y y G t (A z) at hh
    rw [hX, hY, inv_inv, inv_inv] at hh
    exact hh
  · intro a' b' hsq sa sb
    exact (hAct a' b' hsq sa sb).2

end AnabelianGeometry.WeightFiltration
