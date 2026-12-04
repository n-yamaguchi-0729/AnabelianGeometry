/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.CurveModelsFromMultiplicativeMap
public import Nyll.EtaleFundamentalGroups.Inertia.GenericSourceCurveModelPlaces

/-!
# Scheme realization at the original generic sources

An order-preserving field equivalence and its additive extension realize the
original proper curves and open subschemes. The supplied closed-point map is
recovered through the literal generic-source places, and the open isomorphism
retains the spectrum square for the same field equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.FiniteField

universe v w

/-- Realize a field equivalence at the original generic sources, retaining
the original closed-point correspondence and both generic-source squares. -/
theorem exists_genericSourceSchemeIso_of_fieldEquiv
    {k F₁ F₂ : Type} [Field k] [Finite k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂]
    {X₁ X₂ U₁ U₂ : Scheme} [IsIntegral X₁] [IsIntegral X₂]
    [Nonempty U₁] [Nonempty U₂]
    (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (p₁ : Spec (.of F₁) ⟶ U₁) (p₂ : Spec (.of F₂) ⟶ U₂)
    [IsDominant (p₁ ≫ j₁)] [IsPreimmersion (p₁ ≫ j₁)]
    [IsDominant (p₂ ≫ j₂)] [IsPreimmersion (p₂ ≫ j₂)]
    (hp₁ : (p₁ ≫ j₁) ≫ c₁ = Spec.map (CommRingCat.ofHom (algebraMap k F₁)))
    (hp₂ : (p₂ ≫ j₂) ≫ c₂ = Spec.map (CommRingCat.ofHom (algebraMap k F₂)))
    (Φ : F₁ ≃+* F₂) (v : Place k F₁ ≃ Place k F₂)
    (hord : ∀ P a, (v P).ord (Φ a) = P.ord a)
    {L₁ : Type v} {L₂ : Type w} [Field L₁] [Field L₂]
    (i₁ : F₁ →+* L₁) (i₂ : F₂ →+* L₂) (ΦGeom : L₁ ≃+* L₂)
    (hbase : ∀ a, ΦGeom (i₁ a) = i₂ (Φ a))
    (eX : closedPoints X₁ ≃ closedPoints X₂)
    (hplaces : ∀ x, v (closedPointSourcePlaceEquiv c₁ (p₁ ≫ j₁) hp₁ x) =
      closedPointSourcePlaceEquiv c₂ (p₂ ≫ j₂) hp₂ (eX x))
    (hboundary : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂) :
    ∃ (τ : k ≃+* k) (eC : X₁ ≅ X₂) (u : U₁ ≅ U₂),
      (∀ a, Φ (algebraMap k F₁ a) = algebraMap k F₂ (τ a)) ∧
      (eC.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁) ∧
      (∀ x : closedPoints X₁, eC.hom x.val = (eX x).val) ∧
      (u.hom ≫ j₂ = j₁ ≫ eC.hom) ∧
      ((p₁ ≫ j₁) ≫ eC.hom =
        Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ (p₂ ≫ j₂)) ∧
      (p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂) := by
  let N₁ := CurveModel.ofGenericFieldSource c₁ (p₁ ≫ j₁) hp₁
  let N₂ := CurveModel.ofGenericFieldSource c₂ (p₂ ≫ j₂) hp₂
  let places₁ : closedPoints X₁ ≃ Place k F₁ := N₁.placeEquiv
  let places₂ : closedPoints X₂ ≃ Place k F₂ := N₂.placeEquiv
  have hplaces₁ : places₁ = closedPointSourcePlaceEquiv c₁ (p₁ ≫ j₁) hp₁ :=
    genericSourceCurveModel_placeEquiv c₁ (p₁ ≫ j₁) hp₁
  have hplaces₂ : places₂ = closedPointSourcePlaceEquiv c₂ (p₂ ≫ j₂) hp₂ :=
    genericSourceCurveModel_placeEquiv c₂ (p₂ ≫ j₂) hp₂
  have hmodelBoundary (P : Place k F₁) :
      (places₁.symm P).val ∉ Set.range j₁ ↔
        (places₂.symm (v P)).val ∉ Set.range j₂ := by
    obtain ⟨x, rfl⟩ := (closedPointSourcePlaceEquiv c₁ (p₁ ≫ j₁) hp₁).surjective P
    rw [hplaces₁, hplaces₂, hplaces x,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hboundary x
  have : @IsOpenImmersion U₁ N₁.C j₁ := (inferInstance : IsOpenImmersion j₁)
  have : @IsOpenImmersion U₂ N₂.C j₂ := (inferInstance : IsOpenImmersion j₂)
  obtain ⟨Ψ, hΨ, τ, hτ, eC, heC, hfield, hpoint, u, hu⟩ :=
    FunctionField.exists_openSchemeIso_of_multiplicativeExtension_over_finite_constants
      (K₁ := k) (K₂ := k) rfl Φ.toMulEquiv v hord
      i₁ i₂ ΦGeom hbase N₁ N₂ j₁ j₂ hmodelBoundary
  have hΨΦ : Ψ = Φ := by
    apply RingEquiv.ext
    intro a
    exact congrArg (fun f : F₁ ≃* F₂ => f a) hΨ
  subst Ψ
  have hclosed (x : closedPoints X₁) : eC.hom x.val = (eX x).val := by
    have hmodel : v (places₁ x) = places₂ (eX x) :=
      (congrArg v
        (congrArg (fun f : closedPoints X₁ ≃ Place k F₁ => f x) hplaces₁)).trans
        ((hplaces x).trans
          (congrArg (fun f : closedPoints X₂ ≃ Place k F₂ => f (eX x)) hplaces₂).symm)
    have hinverse : places₂.symm (v (places₁ x)) = eX x :=
      (congrArg places₂.symm hmodel).trans (places₂.symm_apply_apply (eX x))
    have hpointOriginal : eC.hom x.val = (places₂.symm (v (places₁ x))).val := hpoint x
    exact hpointOriginal.trans (congrArg (fun y : closedPoints X₂ => y.val) hinverse)
  have hcompact := CurveModel.genericSource_comp_iso_eq_of_functionFieldMap
    Φ N₁ N₂ eC hfield
  rw [CurveModel.ofGenericFieldSource_generic,
    CurveModel.ofGenericFieldSource_generic] at hcompact
  have hsource : p₁ ≫ u.hom =
      Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂ := by
    apply (cancel_mono j₂).mp
    exact (Category.assoc p₁ u.hom j₂).trans
      ((congrArg (fun f : U₁ ⟶ X₂ => p₁ ≫ f) hu).trans
        ((Category.assoc p₁ j₁ eC.hom).symm.trans
          (hcompact.trans
            (Category.assoc (Spec.map (CommRingCat.ofHom Φ.symm.toRingHom)) p₂ j₂).symm)))
  exact ⟨τ, eC, u, hτ, heC, hclosed, hu, hcompact, hsource⟩

end AnabelianGeometry.FiniteField
