/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PlaceLiftedOpenIsoSquares
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiftedPlaceGenericAbelianComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedCurveProjectionSquares
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedCurveAbelianSpecializationLift
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.LiftedGenericOpenIsomorphism

/-! # The original generic isomorphism lifting a completed residue comparison -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups AnabelianGeometry.ArithmeticIsomorphisms ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

section

variable (k F K L : Type) [Field k] [Field F] [Field K] [Field L]
  [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [Algebra K L]
  {A R l κ X Y XF YF U V Q₁ Q₂ W₁ W₂ : Scheme}
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  (fF : XF ⟶ Spec (.of F)) (gF : YF ⟶ Spec (.of F))
  (pF : XF ⟶ X) (qF : YF ⟶ Y)
  (hX : IsPullback fF pF (Spec.algebraMap k F) f)
  (hY : IsPullback gF qF (Spec.algebraMap k F) g)
  (fA : U ⟶ A) (gA : V ⟶ A) (b : R ⟶ A) (η : Spec (.of F) ⟶ A)
  (ρ : Spec (.of L) ⟶ R) (s : l ⟶ A) (r : κ ⟶ R) (β : κ ⟶ l)
  (u : XF ⟶ U) (v : YF ⟶ V)
  (hU : IsPullback fF u η fA) (hV : IsPullback gF v η gA)
  (fR : Q₁ ⟶ R) (gR : Q₂ ⟶ R)
  (w₁ : W₁ ⟶ Spec (.of L)) (w₂ : W₂ ⟶ Spec (.of L))
  (a₁ : W₁ ⟶ Q₁) (a₂ : W₂ ⟶ Q₂)
  (fₛ : pullback s fA ⟶ l) (gₛ : pullback s gA ⟶ l)
  (hfₛ : fₛ = pullback.fst s fA) (hgₛ : gₛ = pullback.fst s gA)
  (J₁ : pullback r fR ≅ pullback β fₛ) (J₂ : pullback r gR ≅ pullback β gₛ)

local notation "bF" => Spec.algebraMap k F
local notation "bK" => Spec.algebraMap k K
local notation "δ" => Spec.algebraMap F K
local notation "γ" => Spec.algebraMap K L

include hX hY hU hV hfₛ hgₛ in
/-- Lift the actual residue isomorphism through the same open models and
compare the original geometric abelian actions modulo the exponent. -/
theorem exists_originalGenericIso_modPowers_of_completedResidue
    (S₁ : OriginalCompletedCurveProjectionSquares fA b δ γ ρ s r β fF u pF
      (pullback.snd bK f) (pullback.fst bK f) fR w₁ a₁ fₛ J₁)
    (S₂ : OriginalCompletedCurveProjectionSquares gA b δ γ ρ s r β gF v qF
      (pullback.snd bK g) (pullback.fst bK g) gR w₂ a₂ gₛ J₂)
    (I : U ≅ V) (hI : I.hom ≫ gA = fA)
    (H : pullback s fA ≅ pullback s gA) (hH : H.hom ≫ gₛ = fₛ)
    (hLift : H.hom ≫ pullback.snd s gA = pullback.snd s fA ≫ I.hom)
    [ConnectedSpace W₂] [ConnectedSpace (pullback r gR : Scheme)]
    [ConnectedSpace (pullback β gₛ : Scheme)] [ConnectedSpace (pullback bK g : Scheme)]
    {Ω₁ Ω₂ Λ₁ Λ₂ Ξ₁ Ξ₂ : Type}
    [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂] [Field Ξ₁] [Field Ξ₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    [IsSepClosed Ξ₁] [IsSepClosed Ξ₂]
    (x₁ : Spec (.of Ω₁) ⟶ W₁) (x₂ : Spec (.of Ω₂) ⟶ W₂)
    (y₁ : Spec (.of Λ₁) ⟶ pullback r fR) (y₂ : Spec (.of Λ₂) ⟶ pullback r gR)
    (x : Spec (.of Ξ₁) ⟶ pullback bK f) (y : Spec (.of Ξ₂) ⟶ pullback bK g)
    (p N : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    [Finite (TopologicalAbelianization π₁ᵉᵗ(y) ⧸
      (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range)]
    {G₁ G₂ H₁ H₂ P₁ P₂ : Type 1} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [Group G₁] [Group G₂] [Group H₁] [Group H₂] [Group P₁] [Group P₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
    [TopologicalSpace P₁] [TopologicalSpace P₂]
    [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup P₂]
    [T2Space G₁] [T2Space G₂]
    [CompactSpace G₁] [CompactSpace G₂] [CompactSpace P₁] [CompactSpace P₂]
    (π₁ : P₁ →ₜ* Γ) (π₂ : P₂ →ₜ* Γ) (e₁ : G₁ ≃ₜ* π₁.ker) (e₂ : G₂ ≃ₜ* π₂.ker)
    (d₁ : π₁ᵉᵗ(y₁ ≫ J₁.hom) →ₜ* H₁) (d₂ : π₁ᵉᵗ(y₂ ≫ J₂.hom) →ₜ* H₂)
    (k₁ : H₁ →ₜ* P₁) (k₂ : H₂ →ₜ* P₂)
    (F₁ : TopologicalAbelianization π₁ᵉᵗ(x) →ₜ* TopologicalAbelianization G₁)
    (F₂ : TopologicalAbelianization π₁ᵉᵗ(y) →ₜ* TopologicalAbelianization G₂)
    (B : TopologicalAbelianization G₁ ≃ₜ* TopologicalAbelianization G₂)
    (C : TopologicalAbelianization π₁ᵉᵗ(x) ≃ₜ* TopologicalAbelianization π₁ᵉᵗ(y))
    (M₁ : CompletedCurveAbelianSpecializationLift a₁ (pullback.snd r fR) S₁.original
      J₁ x₁ y₁ x p π₁ d₁ k₁ e₁ F₁)
    (M₂ : CompletedCurveAbelianSpecializationLift a₂ (pullback.snd r gR) S₂.original
      J₂ x₂ y₂ y p π₂ d₂ k₂ e₂ F₂)
    (hSpec : ∀ z, B (F₁ z) = F₂ (C z)) :
    let Hκ := coefficientBaseChangeSchemeIso β fₛ gₛ H hH
    let uₛ := y₁ ≫ J₁.hom
    let vₛ := y₂ ≫ J₂.hom
    (∀ (t : fiber (uₛ ≫ Hκ.hom) ≅ fiber vₛ)
        (z : TopologicalAbelianization π₁ᵉᵗ(uₛ)),
      let Q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₂.ker) N).range
      Q (TopologicalAbelianization.congr e₂
          (TopologicalAbelianization.map M₂.residueTame (geometricAbelianMap uₛ vₛ Hκ.hom t z))) =
        Q (TopologicalAbelianization.congr e₂
          (B (TopologicalAbelianization.map M₁.residueTame z)))) →
    ∃ (G : pullback bF f ≅ pullback bF g)
      (hG : G.hom ≫ pullback.fst bF g = pullback.fst bF f),
      let Gbar := constantCoverIsoScalarExtension k F K f g G hG
      ∃ t : fiber (x ≫ Gbar.hom) ≅ fiber y, ∀ z,
        let U := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(y)) N).range
        U (geometricAbelianMap x y Gbar.hom t z) = U (C z) := by
  intro Hκ uₛ vₛ hGC
  have hHBase : H.hom ≫ pullback.fst s gA = pullback.fst s fA := by
    rw [← hgₛ, ← hfₛ]
    exact hH
  have hResidue : coefficientBaseChangeSchemeIso s fA gA I hI = H := by
    apply Iso.ext
    apply pullback.hom_ext
    · exact (coefficientBaseChangeSchemeIso_fst s fA gA I hI).trans hHBase.symm
    · exact (coefficientBaseChangeSchemeIso_snd s fA gA I hI).trans hLift.symm
  obtain ⟨IF, hIF, IR, hIR, Iη, _, _, hIη, hIFSquare, hClosed⟩ :=
    exists_liftedPlaceOpenIsoSquares fA gA b η δ γ ρ s r β I hI fF gF u v hU hV
      fR gR S₁.relative S₂.relative S₁.relativeCartesian S₂.relativeCartesian
      w₁ w₂ a₁ a₂ S₁.geometricCartesian S₂.geometricCartesian
      S₁.split S₂.split S₁.splitCartesian S₂.splitCartesian S₁.relativeSquare S₂.relativeSquare
      H hResidue fₛ gₛ hfₛ hgₛ J₁ J₂ S₁.closedCoefficient S₂.closedCoefficient
      S₁.closedProjection S₂.closedProjection
  let K₁ := hX.isoPullback.symm
  let K₂ := hY.isoPullback.symm
  have hK₁ : K₁.hom ≫ fF = pullback.fst bF f := by
    rw [← hX.isoPullback_hom_fst]
    exact hX.isoPullback.inv_hom_id_assoc _
  have hK₂ : K₂.hom ≫ gF = pullback.fst bF g := by
    rw [← hY.isoPullback_hom_fst]
    exact hY.isoPullback.inv_hom_id_assoc _
  let G := K₁ ≪≫ IF ≪≫ K₂.symm
  have hG := literalLiftedGenericIso_hom_base k F f g fF gF K₁ K₂ hK₁ hK₂ IF hIF
  let Gbar := constantCoverIsoScalarExtension k F K f g G hG
  have hP₁ := S₁.splitCartesian.w.symm.trans S₁.originalCartesian.w
  have hP₂ := S₂.splitCartesian.w.symm.trans S₂.originalCartesian.w
  have hPS₁ : S₁.split ≫ pullback.snd δ fF ≫ K₁.inv ≫ pullback.snd bF f =
      S₁.original ≫ pullback.snd bK f := by
    change S₁.split ≫ pullback.snd δ fF ≫ hX.isoPullback.hom ≫ pullback.snd bF f = _
    rw [hX.isoPullback_hom_snd]
    exact S₁.splitSquare.symm
  have hPS₂ : S₂.split ≫ pullback.snd δ gF ≫ K₂.inv ≫ pullback.snd bF g =
      S₂.original ≫ pullback.snd bK g := by
    change S₂.split ≫ pullback.snd δ gF ≫ hY.isoPullback.hom ≫ pullback.snd bF g = _
    rw [hY.isoPullback_hom_snd]
    exact S₂.splitSquare.symm
  have hGeom : S₁.original ≫ Gbar.hom = Iη.hom ≫ S₂.original :=
    literalLiftedGenericIso_originalProjectionSquare k F K f g fF gF
      K₁ K₂ hK₁ hK₂ IF hIF Iη S₁.split S₂.split S₁.original S₂.original
      hP₁ hPS₁ hP₂ hPS₂ hIFSquare
  let a := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut M₁.relativePath)).comp
    (fundamentalGroupHom a₁ x₁)
  let b' := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut M₂.relativePath)).comp
    (fundamentalGroupHom a₂ x₂)
  let sp₁ := TopologicalAbelianization.lift (M₁.relativeRestriction.comp a)
  let sp₂ := TopologicalAbelianization.lift (M₂.relativeRestriction.comp b')
  have hRaw (z : TopologicalAbelianization π₁ᵉᵗ(x₁)) :
      sp₂ (M₂.originalEquiv.symm (C (M₁.originalEquiv z))) = B (sp₁ z) := by
    have hs := hSpec (M₁.originalEquiv z)
    have hF₁ (v : TopologicalAbelianization π₁ᵉᵗ(x)) :
        F₁ v = sp₁ (M₁.originalEquiv.symm v) := DFunLike.congr_fun M₁.transport v
    have hF₂ (v : TopologicalAbelianization π₁ᵉᵗ(y)) :
        F₂ v = sp₂ (M₂.originalEquiv.symm v) := DFunLike.congr_fun M₂.transport v
    rw [hF₁, hF₂, M₁.originalEquiv.symm_apply_apply] at hs
    exact hs.symm
  obtain ⟨t⟩ := nonempty_fiber_iso (x ≫ Gbar.hom) y
  have hMod := liftedPlaceGenericAbelianMap_modPowers fR gR r IR hIR Iη a₁ a₂ hIη
    S₁.original S₂.original Gbar hGeom J₁ J₂ Hκ hClosed
    x₁ x₂ x y y₁ y₂ uₛ vₛ M₁.originalPath M₂.originalPath (Iso.refl _) (Iso.refl _)
    M₁.relativePath M₂.relativePath p N hpN (ContinuousMonoidHom.toContinuousMonoidHom B)
    M₁.primeToClosed M₁.relativeRestriction M₂.relativeRestriction
    (TopologicalAbelianization.map M₁.residueTame) (TopologicalAbelianization.map M₂.residueTame)
    M₁.residueAbelian M₂.residueAbelian (TopologicalAbelianization.congr e₂).toMulEquiv hGC
    M₁.originalEquiv M₂.originalEquiv M₁.originalEquiv_apply M₂.originalEquiv_apply
    C M₂.surjective M₂.primary hRaw t
  exact ⟨G, hG, t, hMod⟩

end

end AnabelianGeometry.WeightFiltration
