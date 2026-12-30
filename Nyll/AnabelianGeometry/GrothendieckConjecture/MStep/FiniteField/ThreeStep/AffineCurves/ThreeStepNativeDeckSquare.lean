/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckOverComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismFunctoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteDivisorialFiniteQuotientCompatibility
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.ThreeStep.AffineCurves.ThreeStepSchemeDeckDescent
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MixedAffineCurveReconstruction
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedSchemeAbelianComparison
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ThreeStepCoverMixedGroup
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GaloisCechDescent
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Actual native deck squares from original three-step representatives

The native field maps and closure extensions of the actual deck schemes are
constructed. Ambient monodromy constructs their geometric-kernel and first
maps. The original representative formula for the mixed cover transport
then identifies its first map, and first-inner scheme rigidity proves the
actual deck square. No native deck comparison or scalar agreement is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

private theorem relabel_conjugated_map {P Q G H : Type*} [Group P] [Group Q] [Group G] [Group H]
    (sourceLabel : P ≃* G) (targetLabel : Q ≃* H)
    (reconstruct marked : P → Q) (transport : G → H) (b : Q)
    (realization : ∀ x, reconstruct x = b * marked x * b⁻¹)
    (square : ∀ x, targetLabel (marked x) = transport (sourceLabel x))
    (z : G) :
    targetLabel (reconstruct (sourceLabel.symm z)) =
      targetLabel b * transport z * (targetLabel b)⁻¹ := by
  rw [realization, map_mul, map_mul, map_inv, square, sourceLabel.apply_symm_apply]

attribute [local instance]
  threeStepOpenSubgroupTopologicalGroup
  threeStepOpenSubgroupCompact
  threeStepKernelCompact

local notation "ξ[" U "]" =>
  Scheme.genericExtensionMorphism U (SeparableClosure (Scheme.functionField U))
local notation "ρ[" k ", " κ ", " c ", " j ", " U "]" =>
  arithmeticFundamentalGroupHom k κ (j ≫ c) (ξ[U])

/-- The first map of an individual native deck transformation, with its
actual Galois comparison and its arithmetic subgroup representatives. -/
private theorem exists_nativeDeckFirstEquiv_with_galois_comparison
    {W B : Scheme.{0}} [IsIntegral W] [ConnectedSpace B]
    (v : W ⟶ B) [IsFiniteEtale v]
    (σ : Aut (FiniteEtale.mk v))
    (Ψ : W.functionField ≃+* W.functionField)
    (a : SeparableClosure W.functionField ≃+* SeparableClosure W.functionField)
    (ha : ∀ z, a (algebraMap W.functionField (SeparableClosure W.functionField) z) =
      algebraMap W.functionField (SeparableClosure W.functionField) (Ψ z))
    (hp : W.fromSpecStalk (genericPoint W) ≫ (deckSchemeIso (FiniteEtale.mk v) σ).hom =
      Spec.map (CommRingCat.ofHom Ψ.symm.toRingHom) ≫ W.fromSpecStalk (genericPoint W))
    {L G : Type*} [Group L] [TopologicalSpace L] [T2Space L]
    [Group G] [TopologicalSpace G] [T2Space G]
    (πB : π₁ᵉᵗ(ξ[W] ≫ v) →ₜ* G) (πW : π₁ᵉᵗ(ξ[W]) →ₜ* L)
    (r : L →* G) (hr : Function.Injective r)
    (hπ : ∀ z : π₁ᵉᵗ(ξ[W]), πB (fundamentalGroupHom v (ξ[W]) z) = r (πW z))
    (N : Subgroup π₁ᵉᵗ(ξ[W] ≫ v)) [normal : N.Normal]
    (e : π₁ᵉᵗ(ξ[W]) ≃ₜ* N)
    (he : ∀ z : π₁ᵉᵗ(ξ[W]), (e z).val = fundamentalGroupHom v (ξ[W]) z)
    (g : π₁ᵉᵗ(ξ[W] ≫ v))
    (hg : (fiber (ξ[W] ≫ v)).map σ.asIso.hom
      (liftedFiberPointOverComposite (FiniteEtale.mk v) (ξ[W])) =
      g.asIso.hom.app (FiniteEtale.mk v)
        (liftedFiberPointOverComposite (FiniteEtale.mk v) (ξ[W]))) :
    let ρ : N →ₜ* G := πB.comp (ProCGroups.ContinuousMonoidHom.subtype N)
    let _ : ρ.toMonoidHom.ker.Normal := MonoidHom.normal_ker ρ.toMonoidHom
    let _ : Group (ArithmeticFirstQuotient ρ.toMonoidHom.ker) :=
      QuotientGroup.Quotient.group (arithmeticFirstKernel ρ.toMonoidHom.ker)
    ∃ (D : ArithmeticFirstQuotient πW.toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient πW.toMonoidHom.ker)
      (ι : ArithmeticFirstQuotient πW.toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient ρ.toMonoidHom.ker)
      (δ : ArithmeticFirstQuotient ρ.toMonoidHom.ker),
      (∀ t : Gal(SeparableClosure W.functionField/W.functionField),
        D (firstNormalizationGaloisMap (SeparableClosure W.functionField) πW t) =
          firstNormalizationGaloisMap (SeparableClosure W.functionField) πW
            (FunctionField.nativeFieldIsoGaloisEquiv Ψ a ha t)) ∧
      (∀ z : π₁ᵉᵗ(ξ[W]), ι (arithmeticFirstMk πW.toMonoidHom.ker z) =
        arithmeticFirstMk ρ.toMonoidHom.ker (e z)) ∧
      ∀ x : N, ι (D (ι.symm (arithmeticFirstMk ρ.toMonoidHom.ker x))) =
        δ * arithmeticFirstMk ρ.toMonoidHom.ker (MulAut.conjNormal g⁻¹ x) * δ⁻¹ := by
  intro ρ _normal _quotientGroup
  have : IsIntegral (FiniteEtale.mk v).left := inferInstanceAs (IsIntegral W)
  let p := W.fromSpecStalk (genericPoint W)
  let s : W ≅ W := deckSchemeIso (FiniteEtale.mk v) σ
  have ambientDeck := exists_nativeDeckFirstEquiv_of_ambient_marking (FiniteEtale.mk v)
    p σ Ψ a ha hp πB πW r hr hπ
  have deck := @ambientDeck N normal e he g hg
  obtain ⟨D, hD, ι, hι, δ, hd⟩ := deck
  refine ⟨D, ι, δ, ?_, hι, hd⟩
  intro t
  let t' := FunctionField.nativeFieldIsoGaloisEquiv Ψ a ha t
  have sourceGalois := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom W
      (SeparableClosure W.functionField)) t
  have targetGalois := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom W
      (SeparableClosure W.functionField)) t'
  refine (congrArg (fun z => D (arithmeticFirstMk πW.toMonoidHom.ker z))
    sourceGalois).trans ?_
  have image := hD (fieldSourceAbsoluteGaloisHom W.functionField
    (SeparableClosure W.functionField) p t)
  have geometric := schemeIsoFieldSourceGroupEquiv_galois Ψ a ha p p s hp t
  exact image.trans (congrArg (arithmeticFirstMk πW.toMonoidHom.ker)
    (geometric.trans targetGalois.symm))

/-- The original mixed representatives and weak first realization force
actual deck equivariance. The deck field maps, their closure extensions,
first maps, subgroup comparisons and inner corrections are all constructed
from the actual covering schemes and the original monodromy labels. -/
theorem schemeIso_deck_square_of_original_threeStep_representatives
    (k κ : Type) [Field k] [Finite k] [Field κ]
      [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
      {X₁ X₂ U₁ U₂ S T : Scheme}
      [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
      [IsIntegral U₁] [IsNormalIntegral U₁]
      [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
      [ConnectedSpace S] [ConnectedSpace T]
      (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
      [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
      [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
      (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
      [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
      (v₁ : U₁ ⟶ S) (v₂ : U₂ ⟶ T) [IsFiniteEtale v₁] [IsFiniteEtale v₂]
    (f : U₁ ≅ U₂) (fbar : X₁ ≅ X₂) (hf : f.hom ≫ j₂ = j₁ ≫ fbar.hom)
      (Φ : U₁.functionField ≃+* U₂.functionField)
      (hsource : U₁.fromSpecStalk (genericPoint U₁) ≫ f.hom =
        Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ U₂.fromSpecStalk (genericPoint U₂))
      (a : SeparableClosure U₁.functionField ≃+* SeparableClosure U₂.functionField)
      (ha : ∀ z, a (algebraMap U₁.functionField (SeparableClosure U₁.functionField) z) =
        algebraMap U₂.functionField (SeparableClosure U₂.functionField) (Φ z))
      (R : ArithmeticFirstQuotient (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker ≃*
        ArithmeticFirstQuotient (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker)
      (hRnative : ∀ σ : Gal(SeparableClosure U₁.functionField/U₁.functionField),
        R (firstNormalizationGaloisMap (SeparableClosure U₁.functionField)
          (ρ[k, κ, c₁, j₁, U₁]) σ) =
        firstNormalizationGaloisMap (SeparableClosure U₂.functionField) (ρ[k, κ, c₂, j₂, U₂])
          (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ))
      (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
        (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
      {Γ : Type} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
      (πS : π₁ᵉᵗ(ξ[U₁] ≫ v₁) →ₜ* Γ) (πT : π₁ᵉᵗ(ξ[U₂] ≫ v₂) →ₜ* Γ)
      (r : Gal(κ/k) →* Γ) (hr : Function.Injective r)
      (hπ₁ : ∀ z, πS (fundamentalGroupHom v₁ (ξ[U₁]) z) = r (ρ[k, κ, c₁, j₁, U₁] z))
      (hπ₂ : ∀ z, πT (fundamentalGroupHom v₂ (ξ[U₂]) z) = r (ρ[k, κ, c₂, j₂, U₂] z))
      (e : ArithmeticThreeStepQuotient πS.toMonoidHom.ker ≃ₜ*
        ArithmeticThreeStepQuotient πT.toMonoidHom.ker)
      (he : ∀ z, arithmeticThreeStepProjection πT (e z) = arithmeticThreeStepProjection πS z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient πS.toMonoidHom.ker)) [H.toSubgroup.Normal]
      (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection πS).toMonoidHom.ker ≤
        H.toSubgroup)
      (e₁ : π₁ᵉᵗ(ξ[U₁]) ≃ₜ* threeStepCoverPreimage πS H)
      (e₂ : π₁ᵉᵗ(ξ[U₂]) ≃ₜ* threeStepCoverPreimage πT (transportThreeStepCover πS πT e H))
      (he₁ : ∀ z, (e₁ z : π₁ᵉᵗ(ξ[U₁] ≫ v₁)) = fundamentalGroupHom v₁ (ξ[U₁]) z)
      (he₂ : ∀ z, (e₂ z : π₁ᵉᵗ(ξ[U₂] ≫ v₂)) = fundamentalGroupHom v₂ (ξ[U₂]) z)
      (sigma : Set ℕ)
      (q : ArithmeticQuotient sigma (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker)
      (hq : ∀ z, arithmeticProjection sigma (ρ[k, κ, c₂, j₂, U₂]) (q z) =
        arithmeticProjection sigma (ρ[k, κ, c₁, j₁, U₁]) z)
      (hrep : ∀ (z : π₁ᵉᵗ(ξ[U₁])) (w : π₁ᵉᵗ(ξ[U₂])),
        arithmeticThreeStepMk πT.toMonoidHom.ker (e₂ w).val =
          e (arithmeticThreeStepMk πS.toMonoidHom.ker (e₁ z).val) →
        q (arithmeticMk sigma (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker z) =
          arithmeticMk sigma (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker w)
      (b : ArithmeticFirstQuotient (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker)
      (hrealization : ∀ z, R z =
        b * firstEquivOfMarked sigma (ρ[k, κ, c₁, j₁, U₁]) (ρ[k, κ, c₂, j₂, U₂]) q hq z * b⁻¹)
    (σ₁ : Aut (FiniteEtale.mk v₁)) (σ₂ : Aut (FiniteEtale.mk v₂))
    (t₁ : X₁ ≅ X₁) (t₂ : X₂ ≅ X₂)
    (ht₁ : σ₁.asIso.hom.left ≫ j₁ = j₁ ≫ t₁.hom)
    (ht₂ : σ₂.asIso.hom.left ≫ j₂ = j₂ ≫ t₂.hom)
    (g : π₁ᵉᵗ(ξ[U₁] ≫ v₁)) (h : π₁ᵉᵗ(ξ[U₂] ≫ v₂))
    (hg : (fiber (ξ[U₁] ≫ v₁)).map σ₁.asIso.hom
      (liftedFiberPointOverComposite (FiniteEtale.mk v₁) ξ[U₁]) =
      g.asIso.hom.app (FiniteEtale.mk v₁)
        (liftedFiberPointOverComposite (FiniteEtale.mk v₁) ξ[U₁]))
    (hh : (fiber (ξ[U₂] ≫ v₂)).map σ₂.asIso.hom
      (liftedFiberPointOverComposite (FiniteEtale.mk v₂) ξ[U₂]) =
      h.asIso.hom.app (FiniteEtale.mk v₂)
        (liftedFiberPointOverComposite (FiniteEtale.mk v₂) ξ[U₂]))
    (hgh : arithmeticThreeStepMk πT.toMonoidHom.ker h =
      e (arithmeticThreeStepMk πS.toMonoidHom.ker g)) :
    let _ : Algebra k (U₁.functionField) := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k (U₂.functionField) := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) (U₁.functionField)] [IsScalarTower k (RatFunc k) (U₁.functionField)]
      [FunctionField k (U₁.functionField)],
      σ₁.asIso.hom.left ≫ f.hom = f.hom ≫ σ₂.asIso.hom.left ∧
        t₁.hom ≫ fbar.hom = fbar.hom ≫ t₂.hom := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  have : IsIntegral (FiniteEtale.mk v₁).left := inferInstanceAs (IsIntegral U₁)
  have : IsIntegral (FiniteEtale.mk v₂).left := inferInstanceAs (IsIntegral U₂)
  let s₁ : U₁ ≅ U₁ := deckSchemeIso (FiniteEtale.mk v₁) σ₁
  let s₂ : U₂ ≅ U₂ := deckSchemeIso (FiniteEtale.mk v₂) σ₂
  let Ψ₁ : (U₁.functionField) ≃+* (U₁.functionField) :=
    s₁.hom.functionFieldRingEquivOfIsOpenImmersion.symm
  let Ψ₂ : (U₂.functionField) ≃+* (U₂.functionField) :=
    s₂.hom.functionFieldRingEquivOfIsOpenImmersion.symm
  have hsource₁ : (U₁.fromSpecStalk (genericPoint U₁)) ≫ s₁.hom =
      Spec.map (CommRingCat.ofHom Ψ₁.symm.toRingHom) ≫ (U₁.fromSpecStalk (genericPoint U₁)) :=
    (EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk s₁.hom
      (Scheme.Hom.denseRange_of_isOpenImmersion s₁.hom)).symm
  have hsource₂ : (U₂.fromSpecStalk (genericPoint U₂)) ≫ s₂.hom =
      Spec.map (CommRingCat.ofHom Ψ₂.symm.toRingHom) ≫ (U₂.fromSpecStalk (genericPoint U₂)) :=
    (EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk s₂.hom
      (Scheme.Hom.denseRange_of_isOpenImmersion s₂.hom)).symm
  let a₁ := GaloisCohomology.nativeFieldIsoClosureEquiv Ψ₁
  let a₂ := GaloisCohomology.nativeFieldIsoClosureEquiv Ψ₂
  have ha₁ := GaloisCohomology.nativeFieldIsoClosureEquiv_algebraMap Ψ₁
  have ha₂ := GaloisCohomology.nativeFieldIsoClosureEquiv_algebraMap Ψ₂
  have sourceNormal : (threeStepCoverPreimage πS H).toSubgroup.Normal :=
    threeStepCoverPreimage_normal πS H
  have : (transportThreeStepCover πS πT e H).toSubgroup.Normal :=
    transportThreeStepCover_normal πS πT e H
  have targetNormal :
      (threeStepCoverPreimage πT (transportThreeStepCover πS πT e H)).toSubgroup.Normal :=
    threeStepCoverPreimage_normal πT (transportThreeStepCover πS πT e H)
  have sourceDeck := exists_nativeDeckFirstEquiv_with_galois_comparison
    v₁ σ₁ Ψ₁ a₁ ha₁ hsource₁ πS ρ[k, κ, c₁, j₁, U₁] r hr hπ₁
  obtain ⟨D₁, ι₁, δ₁, hD₁native, hι₁, hd₁⟩ :=
    @sourceDeck (threeStepCoverPreimage πS H).toSubgroup sourceNormal e₁ he₁ g hg
  have targetDeck := exists_nativeDeckFirstEquiv_with_galois_comparison
    v₂ σ₂ Ψ₂ a₂ ha₂ hsource₂ πT ρ[k, κ, c₂, j₂, U₂] r hr hπ₂
  obtain ⟨D₂, ι₂, δ₂, hD₂native, hι₂, hd₂⟩ :=
    @targetDeck (threeStepCoverPreimage πT (transportThreeStepCover πS πT e H)).toSubgroup
      targetNormal e₂ he₂ h hh
  let sourceProjection := threeStepCoverOriginalProjection πS H
  let targetProjection :=
    threeStepCoverOriginalProjection πT (transportThreeStepCover πS πT e H)
  let sourceLabel :
      (ArithmeticFirstQuotient (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker) ≃*
        ArithmeticFirstQuotient sourceProjection.toMonoidHom.ker :=
    ι₁.toMulEquiv
  let targetLabel :
      (ArithmeticFirstQuotient (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker) ≃*
        ArithmeticFirstQuotient targetProjection.toMonoidHom.ker :=
    ι₂.toMulEquiv
  let marked :
      (ArithmeticFirstQuotient (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker) ≃ₜ*
        (ArithmeticFirstQuotient (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker) :=
    firstEquivOfMarked sigma ρ[k, κ, c₁, j₁, U₁] ρ[k, κ, c₂, j₂, U₂] q hq
  let transport := threeStepCoverFirstTransport πS πT e he H hfirst sigma
  have square : ∀ z : (ArithmeticFirstQuotient (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker),
      targetLabel (marked z) = transport (sourceLabel z) :=
    threeStepCoverFirstTransport_actual_first_square πS πT e he H hfirst sigma
      ρ[k, κ, c₁, j₁, U₁] ρ[k, κ, c₂, j₂, U₂] e₁ e₂ sourceLabel targetLabel hι₁ hι₂ q hq hrep
  have hreal := relabel_conjugated_map sourceLabel targetLabel R marked transport b
    hrealization square
  have hghInv : arithmeticThreeStepMk πT.toMonoidHom.ker h⁻¹ =
      e (arithmeticThreeStepMk πS.toMonoidHom.ker g⁻¹) := by
    simpa only [map_inv] using congrArg Inv.inv hgh
  have compareDeck := schemeIso_deck_square_of_threeStep_first_realization
    k κ c₁ c₂ j₁ j₂ f fbar hf s₁ s₂ t₁ t₂ ht₁ ht₂ Φ Ψ₁ Ψ₂
    hsource hsource₁ hsource₂ a a₁ a₂ ha ha₁ ha₂ R D₁.toMulEquiv D₂.toMulEquiv
    hRnative hD₁native hD₂native hhyperbolic πS πT e he H hfirst sigma
  have compareLabels := compareDeck sourceLabel targetLabel g⁻¹ h⁻¹ hghInv
    δ₁ δ₂ (targetLabel b)
  have compareModels := compareLabels hd₁ hd₂ hreal
  change s₁.hom ≫ f.hom = f.hom ≫ s₂.hom ∧ t₁.hom ≫ fbar.hom = fbar.hom ≫ t₂.hom
  exact compareModels

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ S T : Scheme}
  [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [ConnectedSpace S] [ConnectedSpace T]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  (v₁ : U₁ ⟶ S) (v₂ : U₂ ⟶ T) [IsFiniteEtale v₁] [IsFiniteEtale v₂]

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "xi₁" => ξ[U₁]
local notation "xi₂" => ξ[U₂]
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) xi₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) xi₂
local notation "A₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "A₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))

variable (f : U₁ ≅ U₂) (fbar : X₁ ≅ X₂) (hf : f.hom ≫ j₂ = j₁ ≫ fbar.hom)
  (Φ : U₁.functionField ≃+* U₂.functionField)
  (hsource : U₁.fromSpecStalk (genericPoint U₁) ≫ f.hom =
    Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ U₂.fromSpecStalk (genericPoint U₂))
  (a : SeparableClosure U₁.functionField ≃+* SeparableClosure U₂.functionField)
  (ha : ∀ z, a (algebraMap U₁.functionField (SeparableClosure U₁.functionField) z) =
    algebraMap U₂.functionField (SeparableClosure U₂.functionField) (Φ z))
  (R : ArithmeticFirstQuotient (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker ≃*
    ArithmeticFirstQuotient (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker)
  (hRnative : ∀ σ : Gal(SeparableClosure U₁.functionField/U₁.functionField),
    R (firstNormalizationGaloisMap (SeparableClosure U₁.functionField) (ρ[k, κ, c₁, j₁, U₁]) σ) =
    firstNormalizationGaloisMap (SeparableClosure U₂.functionField) (ρ[k, κ, c₂, j₂, U₂])
      (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ))
  (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (πS : π₁ᵉᵗ(ξ[U₁] ≫ v₁) →ₜ* Γ) (πT : π₁ᵉᵗ(ξ[U₂] ≫ v₂) →ₜ* Γ)
  (r : Gal(κ/k) →* Γ) (hr : Function.Injective r)
  (hπ₁ : ∀ z, πS (fundamentalGroupHom v₁ (ξ[U₁]) z) = r (ρ[k, κ, c₁, j₁, U₁] z))
  (hπ₂ : ∀ z, πT (fundamentalGroupHom v₂ (ξ[U₂]) z) = r (ρ[k, κ, c₂, j₂, U₂] z))
  (e : ArithmeticThreeStepQuotient πS.toMonoidHom.ker ≃ₜ*
    ArithmeticThreeStepQuotient πT.toMonoidHom.ker)
  (he : ∀ z, arithmeticThreeStepProjection πT (e z) = arithmeticThreeStepProjection πS z)
  (H : OpenSubgroup (ArithmeticThreeStepQuotient πS.toMonoidHom.ker)) [H.toSubgroup.Normal]
  (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection πS).toMonoidHom.ker ≤
    H.toSubgroup)
  (e₁ : π₁ᵉᵗ(ξ[U₁]) ≃ₜ* threeStepCoverPreimage πS H)
  (e₂ : π₁ᵉᵗ(ξ[U₂]) ≃ₜ* threeStepCoverPreimage πT (transportThreeStepCover πS πT e H))
  (he₁ : ∀ z, (e₁ z : π₁ᵉᵗ(ξ[U₁] ≫ v₁)) = fundamentalGroupHom v₁ (ξ[U₁]) z)
  (he₂ : ∀ z, (e₂ z : π₁ᵉᵗ(ξ[U₂] ≫ v₂)) = fundamentalGroupHom v₂ (ξ[U₂]) z)
  (sigma : Set ℕ)
  (q : ArithmeticQuotient sigma (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker)
  (hq : ∀ z, arithmeticProjection sigma (ρ[k, κ, c₂, j₂, U₂]) (q z) =
    arithmeticProjection sigma (ρ[k, κ, c₁, j₁, U₁]) z)
  (hrep : ∀ (z : π₁ᵉᵗ(ξ[U₁])) (w : π₁ᵉᵗ(ξ[U₂])),
    arithmeticThreeStepMk πT.toMonoidHom.ker (e₂ w).val =
      e (arithmeticThreeStepMk πS.toMonoidHom.ker (e₁ z).val) →
    q (arithmeticMk sigma (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker z) =
      arithmeticMk sigma (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker w)
  (b : ArithmeticFirstQuotient (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker)
  (hrealization : ∀ z, R z =
    b * firstEquivOfMarked sigma (ρ[k, κ, c₁, j₁, U₁]) (ρ[k, κ, c₂, j₂, U₂]) q hq z * b⁻¹)

include hf hsource ha hRnative hhyperbolic hr hπ₁ hπ₂ he hfirst he₁ he₂ hq hrep hrealization

/-- Original three-step representatives force the actual open deck square;
each proper deck extension is constructed from its given open scheme map. -/
theorem schemeIso_open_deck_square_of_original_threeStep_representatives
    (σ₁ : Aut (FiniteEtale.mk v₁)) (σ₂ : Aut (FiniteEtale.mk v₂))
    (g : π₁ᵉᵗ(xi₁ ≫ v₁)) (h : π₁ᵉᵗ(xi₂ ≫ v₂))
    (hg : (fiber (xi₁ ≫ v₁)).map σ₁.asIso.hom
      (liftedFiberPointOverComposite (FiniteEtale.mk v₁) xi₁) =
      g.asIso.hom.app (FiniteEtale.mk v₁)
        (liftedFiberPointOverComposite (FiniteEtale.mk v₁) xi₁))
    (hh : (fiber (xi₂ ≫ v₂)).map σ₂.asIso.hom
      (liftedFiberPointOverComposite (FiniteEtale.mk v₂) xi₂) =
      h.asIso.hom.app (FiniteEtale.mk v₂)
        (liftedFiberPointOverComposite (FiniteEtale.mk v₂) xi₂))
    (hgh : arithmeticThreeStepMk πT.toMonoidHom.ker h =
      e (arithmeticThreeStepMk πS.toMonoidHom.ker g)) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      σ₁.asIso.hom.left ≫ f.hom = f.hom ≫ σ₂.asIso.hom.left := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  obtain ⟨t₁, ht₁⟩ := Scheme.exists_compactificationIso_of_finite_base c₁ c₁ j₁ j₁
    (deckSchemeIso (FiniteEtale.mk v₁) σ₁)
  obtain ⟨t₂, ht₂⟩ := Scheme.exists_compactificationIso_of_finite_base c₂ c₂ j₂ j₂
    (deckSchemeIso (FiniteEtale.mk v₂) σ₂)
  exact (schemeIso_deck_square_of_original_threeStep_representatives
    k κ c₁ c₂ j₁ j₂ v₁ v₂ f fbar hf Φ hsource a ha R hRnative hhyperbolic
    πS πT r hr hπ₁ hπ₂ e he H hfirst e₁ e₂ he₁ he₂ sigma q hq hrep b hrealization
    σ₁ σ₂ t₁ t₂ ht₁.symm ht₂.symm g h hg hh hgh).1

/-- A weak first realization on the actual matched normal covers descends
to an isomorphism of the original base schemes. The deck-group equivalence
and every deck square are consequences of the original three-step labels.
No deck equivariance, proper extension or native compatibility is an input. -/
theorem exists_unique_baseIso_of_original_threeStep_first_realization
    [CategoryTheory.PreGaloisCategory.IsGalois (FiniteEtale.mk v₁)]
    [CategoryTheory.PreGaloisCategory.IsGalois (FiniteEtale.mk v₂)]
    [Surjective v₁] [Surjective v₂] :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      ∃! I : S ≅ T, v₁ ≫ I.hom = f.hom ≫ v₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  let point₁ : (fiber (xi₁ ≫ v₁)).obj (FiniteEtale.mk v₁) :=
    liftedFiberPointOverComposite (FiniteEtale.mk v₁) xi₁
  let point₂ : (fiber (xi₂ ≫ v₂)).obj (FiniteEtale.mk v₂) :=
    liftedFiberPointOverComposite (FiniteEtale.mk v₂) xi₂
  have hstab₁ : MulAction.stabilizer π₁ᵉᵗ(xi₁ ≫ v₁)
      point₁ = (threeStepCoverPreimage πS H).toSubgroup :=
    liftedFiberPoint_stabilizer_eq_of_groupEquiv (xi₁ ≫ v₁) (FiniteEtale.mk v₁)
      xi₁ rfl (threeStepCoverPreimage πS H).toSubgroup e₁ he₁
  have hstab₂ : MulAction.stabilizer π₁ᵉᵗ(xi₂ ≫ v₂)
      point₂ =
      (threeStepCoverPreimage πT (transportThreeStepCover πS πT e H)).toSubgroup :=
    liftedFiberPoint_stabilizer_eq_of_groupEquiv (xi₂ ≫ v₂) (FiniteEtale.mk v₂)
      xi₂ rfl (threeStepCoverPreimage πT (transportThreeStepCover πS πT e H)).toSubgroup e₂ he₂
  obtain ⟨θ, hθ⟩ := exists_threeStepCover_deckEquiv (xi₁ ≫ v₁) (xi₂ ≫ v₂)
    πS πT e H (FiniteEtale.mk v₁) inferInstance point₁
    (FiniteEtale.mk v₂) inferInstance point₂ hstab₁ hstab₂
  have : Surjective (FiniteEtale.mk v₁).hom := inferInstanceAs (Surjective v₁)
  have : Surjective (FiniteEtale.mk v₂).hom := inferInstanceAs (Surjective v₂)
  apply ArithmeticIsomorphisms.exists_unique_schemeIso_of_galois_cover_equivariant
    (FiniteEtale.mk v₁) (FiniteEtale.mk v₂) f θ
  intro σ
  obtain ⟨g, h, hg, hh, hgh⟩ := hθ σ
  exact schemeIso_open_deck_square_of_original_threeStep_representatives
    k κ c₁ c₂ j₁ j₂ v₁ v₂ f fbar hf Φ hsource a ha R hRnative hhyperbolic
    πS πT r hr hπ₁ hπ₂ e he H hfirst e₁ e₂ he₁ he₂ sigma q hq hrep b hrealization
    σ (θ σ) g h hg hh hgh

omit hf hsource ha hRnative hhyperbolic hr hπ₁ hπ₂ he hfirst he₁ he₂ hq hrep hrealization

include hr hπ₁ hπ₂ he hfirst he₁ he₂ hq hrep in
/-- For actual normal covers with at least three source boundary points,
the original marked three-step transport reconstructs and descends an actual
scheme isomorphism. Weak mixed reconstruction supplies the native first
realization; all deck squares and the proper extensions are proved internally.
There is no realization or deck-equivariance hypothesis. -/
theorem exists_baseIso_of_original_threeStep_mixed_cover_transport
    [IsNormalIntegral X₁] [IsAffine U₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected (j₁ ≫ c₁)]
    [CategoryTheory.PreGaloisCategory.IsGalois (FiniteEtale.mk v₁)]
    [CategoryTheory.PreGaloisCategory.IsGalois (FiniteEtale.mk v₂)]
    [Surjective v₁] [Surjective v₂]
    (ℓ : ℕ+) [Fact (ℓ : ℕ).Prime] (hℓ : (ℓ : ℕ) ∈ sigma)
    (pchar : ℕ) [CharP k pchar] (hchar : (ℓ : ℕ) ≠ pchar)
    (hhyper₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
    (hhyper₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
    (hthree : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁)) :
    ∃ (I : S ≅ T) (u : U₁ ≅ U₂), v₁ ≫ I.hom = u.hom ≫ v₂ := by
  let baseAlgebra₁ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let baseAlgebra₂ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  let : Fintype k := Fintype.ofFinite k
  have : IsDominant p₁ := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U₁
  have : IsDominant p₂ := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U₂
  have : SmoothOfRelativeDimension 1 (j₁ ≫ c₁) := by
    change SmoothOfRelativeDimension (0 + 1) (j₁ ≫ c₁)
    infer_instance
  let data := CurveModel.genericFieldSourceRatFuncAlgebra (j₁ ≫ c₁) p₁
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  let : Algebra (RatFunc k) F₁ := data.val
  have : IsScalarTower k (RatFunc k) F₁ := data.property.1
  have : FunctionField k F₁ := data.property.2.1
  obtain ⟨Φ, τ, hconstants, fbar, f, hsource, a, ha, _, hf, _, _, b, hb⟩ :=
    finiteField_mixed_reconstruction k κ c₁ c₂ j₁ j₂
      sigma ℓ hℓ pchar hchar q hq hhyper₁ hhyper₂ hthree
  let R : A₁ ≃ₜ* A₂ := schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ f hsource
    k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hconstants
  have hRnative := schemeIsoFirstNormalizationGaloisMap
    k κ c₁ c₂ j₁ j₂ Φ τ hconstants f hsource a ha
  let geometricConjugator : A₂ := b.val
  have hreal (z : A₁) : R z = geometricConjugator⁻¹ * firstEquivOfMarked sigma π₁ π₂ q hq z *
      (geometricConjugator⁻¹)⁻¹ := by
    rw [inv_inv]
    exact hb z
  obtain ⟨I, hI, _⟩ := exists_unique_baseIso_of_original_threeStep_first_realization
    k κ c₁ c₂ j₁ j₂ v₁ v₂ f fbar hf Φ hsource a ha R.toMulEquiv hRnative hhyper₂
    πS πT r hr hπ₁ hπ₂ e he H hfirst e₁ e₂ he₁ he₂ sigma q hq hrep geometricConjugator⁻¹ hreal
  exact ⟨I, f, hI⟩

include hr hπ₁ hπ₂ he hfirst he₁ he₂ in
/-- Original marked three-step data and actual normal-cover inclusions
construct a scheme isomorphism of the bases whenever the source cover has
at least three boundary points. The mixed map, its arithmetic square, its
original representative formula and the auxiliary prime are all constructed.
Only the actual covers and their geometric models remain as geometric input. -/
theorem exists_baseIso_of_original_threeStep_cover_inclusions
    [IsNormalIntegral X₁] [IsAffine U₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected (j₁ ≫ c₁)]
    [CategoryTheory.PreGaloisCategory.IsGalois (FiniteEtale.mk v₁)]
    [CategoryTheory.PreGaloisCategory.IsGalois (FiniteEtale.mk v₂)]
    [Surjective v₁] [Surjective v₂]
    (hthree : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁)) :
    ∃ (I : S ≅ T) (u : U₁ ≅ U₂), v₁ ≫ I.hom = u.hom ≫ v₂ := by
  have hC (z : π₁ᵉᵗ(xi₁)) :
      threeStepCoverOriginalProjection πS H (e₁ z) = r (π₁ z) := by
    change πS (e₁ z : π₁ᵉᵗ(xi₁ ≫ v₁)) = r (π₁ z)
    rw [he₁, hπ₁]
  have hD (z : π₁ᵉᵗ(xi₂)) :
      threeStepCoverOriginalProjection πT (transportThreeStepCover πS πT e H) (e₂ z) =
        r (π₂ z) := by
    change πT (e₂ z : π₁ᵉᵗ(xi₂ ≫ v₂)) = r (π₂ z)
    rw [he₂, hπ₂]
  obtain ⟨qM, hqM, hrepM⟩ := exists_threeStepCoverMixedTransport_of_restricted_markings
    πS πT e he H hfirst Set.univ π₁ π₂ r hr e₁ e₂ hC hD
  have hhyper₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ) := by omega
  have hhyper₂ := (hyperbolic_iff_of_marked_mixed k κ c₁ c₂ j₁ j₂ xi₁ xi₂
    Set.univ qM hqM).mp hhyper₁
  obtain ⟨n, hn, hnPrime⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  let ℓ : ℕ+ := ⟨n, hnPrime.pos⟩
  have : Fact (ℓ : ℕ).Prime := ⟨hnPrime⟩
  have hchar : (ℓ : ℕ) ≠ ringChar k := by
    change n ≠ ringChar k
    omega
  exact exists_baseIso_of_original_threeStep_mixed_cover_transport
    k κ c₁ c₂ j₁ j₂ v₁ v₂ πS πT r hr hπ₁ hπ₂ e he H hfirst e₁ e₂ he₁ he₂
    Set.univ qM hqM hrepM ℓ (Set.mem_univ _) (ringChar k) hchar hhyper₁ hhyper₂ hthree

end AnabelianGeometry.FiniteField
