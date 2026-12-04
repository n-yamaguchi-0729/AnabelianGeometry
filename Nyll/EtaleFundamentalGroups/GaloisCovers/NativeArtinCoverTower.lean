/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeArtinCoverTransfer
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeCoverConjugation
public import Nyll.ProCGroups.Abelian.FirstCoverTowerCovariance

/-!
# Native transfer between two original finite covers

Two actual covering sources inside the same original separable closure
give surjective maps to their original covering subgroups. If the upper
subgroup is contained in the lower one, the actual source squares prove
the native subgroup-transfer square directly inside the original group.

The original generic kernel fixes the upper covering source, so the
kernel containment is proved from that actual cover. No identification of
an iterated covering scheme, no native-transfer square, and no reciprocity
compatibility is assumed. The result applies to every pair of constant
stages, including a cofinal tail of good stages.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients FunctionField LocalClassFieldTheory ClassFormation

namespace AlgebraicGeometry.FiniteEtale

/-- The actual equality transport of a pointed map is conjugation by
its equality-induced fiber isomorphism. -/
private theorem towerPointedHom_eq_conjAut
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (h : x ≫ f = y) (a : π₁ᵉᵗ(x)) :
    pointedFundamentalGroupHom f x y h a =
      CategoryTheory.PreGaloisCategory.continuousConjAut
        (eqToIso (congrArg fiber h)) (fundamentalGroupHom f x a) := by
  subst y
  rfl

variable (K F L Ω : Type u) [Field K] [Field F] [Field L] [Field Ω]
  [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
  [Algebra K Ω] [Algebra F Ω] [Algebra L Ω]
  [IsScalarTower K F Ω] [IsScalarTower K L Ω] [IsScalarTower F L Ω]
  [FiniteDimensional F L] [IsGalois F L]
  [IsSepClosure K Ω] [IsSepClosure F Ω] [IsSepClosure L Ω] [IsSepClosed Ω]
  {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  (p : Spec (.of K) ⟶ X)
  (WF WL : FiniteEtale X)
  [IsIntegral WF.left] [IsNormalIntegral WF.left]
  [IsIntegral WL.left] [IsNormalIntegral WL.left]
  (pF : Spec (.of F) ⟶ WF.left) [IsDominant pF] [IsPreimmersion pF]
  (pL : Spec (.of L) ⟶ WL.left) [IsDominant pL] [IsPreimmersion pL]
  (hF : (ξ F Ω ≫ pF) ≫ WF.hom = ξ K Ω ≫ p)
  (hL : (ξ L Ω ≫ pL) ≫ WL.hom = ξ K Ω ≫ p)
  (MF ML : OpenNormalSubgroup π₁ᵉᵗ(ξ K Ω ≫ p))
  (hLM : ML.toSubgroup ≤ MF.toSubgroup)
  (eWF : π₁ᵉᵗ(ξ F Ω ≫ pF) ≃ₜ* MF.toSubgroup)
  (eWL : π₁ᵉᵗ(ξ L Ω ≫ pL) ≃ₜ* ML.toSubgroup)
  (heWF : ∀ g : π₁ᵉᵗ(ξ F Ω ≫ pF),
    (eWF g).val = pointedFundamentalGroupHom WF.hom
      (ξ F Ω ≫ pF) (ξ K Ω ≫ p) hF g)
  (heWL : ∀ g : π₁ᵉᵗ(ξ L Ω ≫ pL),
    (eWL g).val = pointedFundamentalGroupHom WL.hom
      (ξ L Ω ≫ pL) (ξ K Ω ≫ p) hL g)
  (eF : SeparableClosure F ≃ₐ[F] Ω)
  (eL : SeparableClosure L ≃ₐ[L] Ω)

include heWF heWL in
omit [IsScalarTower K F L] [IsNormalIntegral X] in
/-- Native original transfer through a literal field inclusion agrees
with original relative transfer between the two actual covering subgroups.
The entire square is derived from their original source maps. -/
theorem nativeAbsoluteTransfer_coverSource_tower
    (a : localAbsoluteAbelianProfinite F) :
    TopologicalAbelianization.congr eWL
        (nativeSourceAbelianHomOfClosure pL eL
          (nativeAbsoluteTransferOfEmbedding F L (coverSourceNativeEmbedding F L Ω eF) a)) =
      openNormalInclusionTransfer ML MF hLM
        (TopologicalAbelianization.congr eWF
          (nativeSourceAbelianHomOfClosure pF eF a)) := by
  have hMFcompact : CompactSpace MF.toSubgroup :=
    isCompact_iff_compactSpace.mp
      (Subgroup.isClosed_of_isOpen MF.toSubgroup MF.isOpen').isCompact
  have hrelativeFinite : Finite (MF.toSubgroup ⧸ (openNormalInclusion ML MF).toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen (openNormalInclusion ML MF).toSubgroup
      (openNormalInclusion ML MF).isOpen'
  let i := coverSourceNativeEmbedding F L Ω eF
  let H := embeddedTransferAbstractField F L i
  have hHnormal : H.field.toSubgroup.Normal := by
    change (finiteGaloisFieldRangeOfEmbedding F L i).fixingSubgroup.Normal
    infer_instance
  have hHfinite : Finite (Gal(SeparableClosure F/F) ⧸ H.field.toSubgroup) :=
    ambientQuotientFiniteOfAbstractFinite F (SeparableClosure F) H.field H.finite
  let N := finiteAbstractOpenNormal F (SeparableClosure F) H
  let f := (ContinuousMonoidHom.toContinuousMonoidHom eWF).comp
    (nativeSourceGaloisHomOfClosure pF eF)
  have hf : Function.Surjective f :=
    eWF.surjective.comp (nativeSourceGaloisHomOfClosure_surjective pF eF)
  have hfimage (σ : Gal(SeparableClosure F/F)) :
      (f σ).val =
        fieldSourceAbsoluteGaloisHom K Ω p ((AlgEquiv.autCongr eF σ).restrictScalars K) := by
    change (eWF (nativeSourceGaloisHomOfClosure pF eF σ)).val = _
    rw [heWF, towerPointedHom_eq_conjAut]
    exact fieldSourceAbsoluteGaloisHom_naturality K F Ω
      (X := X) (Y := WF.left) WF.hom pF p hF
      (AlgEquiv.autCongr eF σ)
  have hker : f.toMonoidHom.ker ≤ N.toSubgroup := by
    intro σ hσ
    change σ ∈ (finiteGaloisFieldRangeOfEmbedding F L i).fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro x ⟨b, rfl⟩
    have hsource : fieldSourceAbsoluteGaloisHom K Ω p
        ((AlgEquiv.autCongr eF σ).restrictScalars K) = 1 :=
      (hfimage σ).symm.trans (congrArg Subtype.val hσ)
    have hfix := fieldSourceKernel_fixes_coverSource K L Ω WL p pL hL
      ((AlgEquiv.autCongr eF σ).restrictScalars K) hsource b
    apply eF.injective
    calc
      eF (σ (i b)) = AlgEquiv.autCongr eF σ (algebraMap L Ω b) := rfl
      _ = algebraMap L Ω b := hfix
      _ = eF (i b) := (coverSourceNativeEmbedding_apply F L Ω eF b).symm
  let aLNative : Algebra L (SeparableClosure F) := i.toRingHom.toAlgebra
  let eFL : SeparableClosure F ≃ₐ[L] Ω :=
    { eF.toRingEquiv with commutes' := coverSourceNativeEmbedding_apply F L Ω eF }
  let eBridge : SeparableClosure L ≃ₐ[L] Ω :=
    (embeddedTransferClosureEquiv F L i).trans eFL
  let g := (ContinuousMonoidHom.toContinuousMonoidHom eWL).comp
    (nativeSourceGaloisHomOfClosure pL eBridge)
  have hg : Function.Surjective g :=
    eWL.surjective.comp (nativeSourceGaloisHomOfClosure_surjective pL eBridge)
  let eG := embeddedTransferAbsoluteGaloisEquiv F L i
  have hgimage (σ : Gal(SeparableClosure L/L)) :
      (g σ).val = fieldSourceAbsoluteGaloisHom K Ω p
        ((AlgEquiv.autCongr eBridge σ).restrictScalars K) := by
    change (eWL (nativeSourceGaloisHomOfClosure pL eBridge σ)).val = _
    rw [heWL, towerPointedHom_eq_conjAut]
    exact fieldSourceAbsoluteGaloisHom_naturality K L Ω
      (X := X) (Y := WL.left) WL.hom pL p hL
      (AlgEquiv.autCongr eBridge σ)
  have hsquare (σ : Gal(SeparableClosure L/L)) :
      (openNormalInclusionEquiv ML MF hLM (g σ)).val = f (eG σ).val := by
    apply Subtype.ext
    change (g σ).val = (f (eG σ).val).val
    rw [hgimage, hfimage]
    apply congrArg (fieldSourceAbsoluteGaloisHom K Ω p)
    apply AlgEquiv.ext
    intro x
    change eF (embeddedTransferClosureEquiv F L i
        (σ ((embeddedTransferClosureEquiv F L i).symm (eF.symm x)))) =
      eF ((eG σ).val (eF.symm x))
    rw [embeddedTransferAbsoluteGaloisEquiv_apply]
  have htransfer := openNormalTransfer_through_cover_equivalences f hf N
    (openNormalInclusion ML MF) hker eG (openNormalInclusionEquiv ML MF hLM)
    g hg hsquare a
  have hnative :
      TopologicalAbelianization.congr eG
          (nativeAbsoluteTransferOfEmbedding F L i a) =
        openNormalTransferTopologicalAbelianization N a :=
    nativeAbsoluteTransferOfEmbedding_comparison F L i a
  have hcancel : (TopologicalAbelianization.congr eG).symm
      (openNormalTransferTopologicalAbelianization N a) =
        nativeAbsoluteTransferOfEmbedding F L i a :=
    (congrArg (TopologicalAbelianization.congr eG).symm hnative.symm).trans
      ((TopologicalAbelianization.congr eG).symm_apply_apply _)
  rw [hcancel] at htransfer
  have habF (b : localAbsoluteAbelianProfinite F) :
      TopologicalAbelianization.map f b =
        TopologicalAbelianization.congr eWF (nativeSourceAbelianHomOfClosure pF eF b) := by
    obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk Gal(SeparableClosure F/F) b
    rfl
  have habL (b : localAbsoluteAbelianProfinite L) :
      TopologicalAbelianization.map g b =
        TopologicalAbelianization.congr eWL
          (nativeSourceAbelianHomOfClosure pL eBridge b) := by
    obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk Gal(SeparableClosure L/L) b
    rfl
  rw [habF, habL, nativeSourceAbelianHomOfClosure_eq pL eBridge eL] at htransfer
  exact htransfer

end AlgebraicGeometry.FiniteEtale
