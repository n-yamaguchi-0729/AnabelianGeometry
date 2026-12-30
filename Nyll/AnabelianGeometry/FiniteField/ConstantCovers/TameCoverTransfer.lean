/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFullAbelianization
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.NestedCoverGroups
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeArtinCoverTransfer
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality

/-! # Tame inclusions and transfer in a tower of constant covers -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

open CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory

open AnabelianGeometry.ArithmeticIsomorphisms

open ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

private theorem normalTransfer_eq_openTransfer
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : OpenNormalSubgroup G) [Finite (G ⧸ H.toSubgroup)]
    (z : TopologicalAbelianization G) :
    openNormalTransferTopologicalAbelianization H z = openSubgroupTransfer H.toOpenSubgroup z := by
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk G z
  exact (openNormalTransferPre_eq_transfer H g).trans
    (openSubgroupTransfer_apply_mk H.toOpenSubgroup g).symm

private theorem nativeAbsoluteTransfer_at_cover_points
    (K L Ω : Type u) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [FiniteDimensional K L] [_root_.IsGalois K L]
    [IsSepClosure K Ω] [IsSepClosure L Ω] [IsSepClosed Ω]
    (eK : SeparableClosure K ≃ₐ[K] Ω)
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (W : FiniteEtale X) [IsIntegral W.left] [IsNormalIntegral W.left]
    (p : Spec (.of K) ⟶ X) [IsDominant p] [IsPreimmersion p]
    (q : Spec (.of L) ⟶ W.left) [IsDominant q] [IsPreimmersion q]
    (eL : SeparableClosure L ≃ₐ[L] Ω)
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ W.left)
    (hx : ξ K Ω ≫ p = x) (hy : ξ L Ω ≫ q = y) (hpoint : y ≫ W.hom = x)
    (H : OpenNormalSubgroup π₁ᵉᵗ(x)) (eW : π₁ᵉᵗ(y) ≃ₜ* H.toSubgroup)
    (heW : ∀ g : π₁ᵉᵗ(y), (eW g).val = pointedFundamentalGroupHom W.hom y x hpoint g)
    (a : LocalClassFieldTheory.localAbsoluteAbelianProfinite K) :
    let : Finite (π₁ᵉᵗ(x) ⧸ H.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen H.toSubgroup H.isOpen'
    (hy ▸ nativeSourceAbelianHomOfClosure q eL
        (FunctionField.nativeAbsoluteTransferOfEmbedding K L
          (coverSourceNativeEmbedding K L Ω eK) a)) =
      (TopologicalAbelianization.congr eW).symm
        (openNormalTransferTopologicalAbelianization H
          (hx ▸ nativeSourceAbelianHomOfClosure p eK a)) := by
  subst x
  subst y
  exact nativeAbsoluteTransfer_coverSource K L Ω eK W p q hpoint H eW heW eL a

section NativeTameConstantCover

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

attribute [local instance] Inertia.placeBaseAmbientAlgebra Inertia.placeBaseAmbientTower
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (c : X ⟶ Spec (.of k)) (j : U ⟶ X) [GeometricallyConnected (j ≫ c)]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω] [IsSepClosed Ω]

local notation "fC" => j ≫ c

local notation "WC" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale U) (pullback fC)
  (originalConstantFieldCover k E)

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "xC" => U.genericExtensionMorphism Ω

local notation "xE" => arithmeticConstantFieldLift k E κ fC xC

local notation "iE" => pointedFundamentalGroupHom
  (CategoryTheory.Comma.hom (MorphismProperty.Comma.toComma WC)) xE xC
  (arithmeticConstantFieldLift_comp k E κ fC xC)

local notation "πC" => arithmeticFundamentalGroupHom k κ fC xC

local notation "πtC" => tameArithmeticProjection k κ c j xC

local notation "GC" => nativeConstantCoverFixingGroup k κ E

local notation "IC" => constantCoverGroupEquivArithmeticPreimage k κ E fC xC GC rfl

local notation "TC" => π₁ᵗ(cE, jE, xE)

local notation "HC" => arithmeticPreimage πtC GC

variable [IsSepClosure U.functionField Ω]

variable [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ]
  [FiniteDimensional k E] [IsIntegral X] [IsNormalIntegral X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
  [IsOpenImmersion j]

variable [IsAlgClosure E κ] [IsSepClosure E κ]

section NestedConstants

open ProCGroups.Abelian

variable (F : IntermediateField k κ) [FiniteDimensional k F]
  [IsAlgClosure F κ] [IsSepClosure F κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
  (hEF : E ≤ F)

local notation "WF" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale U) (pullback fC)
  (originalConstantFieldCover k F)

local notation "cF" => constantBaseChangeCompactificationStructure k F c

local notation "jF" => constantBaseChangeOpen k F c j

local notation "xF" => arithmeticConstantFieldLift k F κ fC xC

local notation "TF" => π₁ᵗ(cF, jF, xF)

local notation "GF" => nativeConstantCoverFixingGroup k κ F

local notation "hGF" => IntermediateField.fixingSubgroup_le hEF

local notation "IE" => constantCoverTameEquivArithmeticPreimage k κ E c j Ω

local notation "IF" => constantCoverTameEquivArithmeticPreimage k κ F c j Ω

local notation "sEF" => arithmeticPreimageInclusion πtC GF GC hGF

local notation "rEF" => constantIntermediatePullbackMap k κ E F hEF fC

local instance nestedTameConstantCover_connected :
    PreGaloisCategory.IsConnected (FiniteEtale.mk rEF) := by
  let W := FiniteEtale.mk rEF
  let : ConnectedSpace W.left := nestedConstantCover_connected k κ fC F
  exact isConnected_of_connectedSpace_left W

local notation "iEF" => pointedFundamentalGroupHom rEF xF xE
  (arithmeticConstantFieldLift_inclusion k κ E F hEF fC xC)

/-- The native tame map of the actual nested constant covers, obtained from
their unique original arithmetic-preimage comparisons. -/
def constantCoverTameInclusion : TF →ₜ* TC :=
  (ContinuousMonoidHom.ofClass (IE).symm).comp
    ((sEF).comp (ContinuousMonoidHom.ofClass IF))

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- Under the original comparisons, the actual tame map is literal inclusion
of the same arithmetic preimages. -/
theorem constantCoverTameInclusion_preimage (z : TF) :
    IE (constantCoverTameInclusion k κ E c j Ω F hEF z) = sEF (IF z) :=
  (IE).apply_symm_apply _

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- The map descends the original pointed finite-cover morphism. The selected
points commute by the defining arithmetic fiber comparison, so no new point
identification or tower-coherence hypothesis is introduced. -/
theorem constantCoverTameInclusion_projection (γ : π₁ᵉᵗ(xF)) :
    constantCoverTameInclusion k κ E c j Ω F hEF (tameProjection cF jF xF γ) =
      tameProjection cE jE xE (iEF γ) := by
  apply (IE).injective
  rw [constantCoverTameInclusion_preimage]
  apply Subtype.ext
  change (IF (tameProjection cF jF xF γ)).val =
    (IE (tameProjection cE jE xE (iEF γ))).val
  rw [constantCoverTameEquivArithmeticPreimage_coe,
    constantCoverTameEquivArithmeticPreimage_coe]
  exact congrArg (tameProjection c j xC)
    (nativeConstantCoverGroup_inclusion k κ E fC xC F hEF γ).symm

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- The representative formula characterizes the actual native tame map. -/
theorem constantCoverTameInclusion_unique
    (t : TF →ₜ* TC)
    (ht : ∀ γ : π₁ᵉᵗ(xF), t (tameProjection cF jF xF γ) =
      tameProjection cE jE xE (iEF γ)) :
    t = constantCoverTameInclusion k κ E c j Ω F hEF := by
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨γ, rfl⟩ := tameProjection_surjective cF jF xF z
  exact (ht γ).trans (constantCoverTameInclusion_projection k κ E c j Ω F hEF γ).symm

/-- Native transfer along the original constant cover, using its actual
open arithmetic subgroup and the unique original pointed comparisons. -/
def constantCoverTameTransfer :
    TopologicalAbelianization TC →ₜ* TopologicalAbelianization TF :=
  (ContinuousMonoidHom.ofClass
    (TopologicalAbelianization.congr IF).symm).comp
      ((arithmeticPreimageTransfer πtC GF GC hGF).comp
        (ContinuousMonoidHom.ofClass
          (TopologicalAbelianization.congr IE)))

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- Native transfer has the original arithmetic-preimage transfer formula. -/
theorem constantCoverTameTransfer_preimage (z : TopologicalAbelianization TC) :
    TopologicalAbelianization.congr IF
        (constantCoverTameTransfer k κ E c j Ω F hEF z) =
      arithmeticPreimageTransfer πtC GF GC hGF
        (TopologicalAbelianization.congr IE z) :=
  (TopologicalAbelianization.congr IF).apply_symm_apply _

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))] in
private theorem tameProjection_kernel_le_nested :
    let M := nativeConstantCoverNestedSubgroup k κ E fC xC F
    let f := (ContinuousMonoidHom.ofClass IE).comp (tameProjection cE jE xE)
    f.toMonoidHom.ker ≤ M.toSubgroup := by
  intro M f γ hγ
  have hval : (IE (tameProjection cE jE xE γ)).val = 1 := congrArg Subtype.val hγ
  have hq : tameProjection c j xC (iE γ) = 1 :=
    (constantCoverTameEquivArithmeticPreimage_coe k κ E c j Ω γ).symm.trans hval
  change πC (iE γ) ∈ GF
  rw [← tameArithmeticProjection_apply_projection k κ c j xC (iE γ), hq, map_one]
  exact (GF).one_mem

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- Original transfer into the actual nested constant cover descends to
the native tame transfer. Both covering maps are the original pointed maps. -/
theorem constantCoverTameTransfer_projection (z : TopologicalAbelianization π₁ᵉᵗ(xE)) :
    let M := nativeConstantCoverNestedSubgroup k κ E fC xC F
    have : Finite (π₁ᵉᵗ(xE) ⧸ M.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen M.toSubgroup M.isOpen'
    constantCoverTameTransfer k κ E c j Ω F hEF
        (TopologicalAbelianization.map (tameProjection cE jE xE) z) =
      TopologicalAbelianization.map (tameProjection cF jF xF)
        ((TopologicalAbelianization.congr
          (nativeConstantCoverNestedGroupEquiv k κ E fC xC F hEF)).symm
            (ProCGroups.FiniteStepSolvableQuotients.openNormalTransferTopologicalAbelianization
              M z)) := by
  intro M hMfinite
  let : Finite F := Module.finite_of_finite k
  have : _root_.IsGalois k F := inferInstance
  have : F.fixingSubgroup.Normal := inferInstance
  have : CompactSpace HC := arithmeticPreimage_compactSpace πtC GC
  let B₀ := (arithmeticPreimage πtC GF).comap
    (arithmeticPreimage πtC GC).toSubgroup.subtype continuous_subtypeVal
  let : IsTopologicalGroup B₀ :=
    inferInstanceAs (IsTopologicalGroup B₀.toSubgroup)
  have hnormal : (GF).toSubgroup.Normal := inferInstanceAs F.fixingSubgroup.Normal
  let B : OpenNormalSubgroup HC :=
    { B₀ with isNormal' := (hnormal.comap (πtC).toMonoidHom).comap (HC).toSubgroup.subtype }
  have : Finite (HC ⧸ B.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen B.toSubgroup B.isOpen'
  let e : B₀ ≃ₜ* arithmeticPreimage πtC GF :=
    Subgroup.subgroupOfContinuousMulEquivOfLe
      (show (arithmeticPreimage πtC GF).toSubgroup ≤
          (arithmeticPreimage πtC GC).toSubgroup from
        fun _ h => hGF h)
  let eW := nativeConstantCoverNestedGroupEquiv k κ E fC xC F hEF
  let f := (ContinuousMonoidHom.ofClass IE).comp (tameProjection cE jE xE)
  let g := (ContinuousMonoidHom.ofClass IF).comp (tameProjection cF jF xF)
  have hf : Function.Surjective f := (IE).surjective.comp (tameProjection_surjective cE jE xE)
  have hg : Function.Surjective g := (IF).surjective.comp (tameProjection_surjective cF jF xF)
  have hker : f.toMonoidHom.ker ≤ M.toSubgroup :=
    tameProjection_kernel_le_nested k κ E c j Ω F
  have hsquare (γ : π₁ᵉᵗ(xF)) : (e.symm (g γ)).val = f (eW γ).val := by
    apply Subtype.ext
    change (IF (tameProjection cF jF xF γ)).val =
      (IE (tameProjection cE jE xE (eW γ).val)).val
    rw [nativeConstantCoverNestedGroupEquiv_coe]
    have h := constantCoverTameInclusion_preimage k κ E c j Ω F hEF
      (tameProjection cF jF xF γ)
    rw [constantCoverTameInclusion_projection] at h
    exact (congrArg Subtype.val h).symm
  have htransfer :=
    ProCGroups.FiniteStepSolvableQuotients.openNormalTransfer_through_cover_equivalences
      f hf M B hker eW e.symm g hg hsquare z
  have hE (a : TopologicalAbelianization π₁ᵉᵗ(xE)) :
      TopologicalAbelianization.congr IE
          (TopologicalAbelianization.map (tameProjection cE jE xE) a) =
        TopologicalAbelianization.map f a :=
    (DFunLike.congr_fun (TopologicalAbelianization.map_comp
      (ContinuousMonoidHom.ofClass IE) (tameProjection cE jE xE)) a).symm
  have hF (a : TopologicalAbelianization π₁ᵉᵗ(xF)) :
      TopologicalAbelianization.congr IF
          (TopologicalAbelianization.map (tameProjection cF jF xF) a) =
        TopologicalAbelianization.map g a :=
    (DFunLike.congr_fun (TopologicalAbelianization.map_comp
      (ContinuousMonoidHom.ofClass IF) (tameProjection cF jF xF)) a).symm
  have hB (a : TopologicalAbelianization HC) :
      (TopologicalAbelianization.congr e.symm).symm
          (ProCGroups.FiniteStepSolvableQuotients.openNormalTransferTopologicalAbelianization
            B a) = arithmeticPreimageTransfer πtC GF GC hGF a := by
    rw [normalTransfer_eq_openTransfer]
    rfl
  rw [hB, ← hE] at htransfer
  apply (TopologicalAbelianization.congr IF).injective
  rw [constantCoverTameTransfer_preimage, hF]
  exact htransfer.symm

omit [IsSepClosure U.functionField Ω] [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ]
  [FiniteDimensional k E] [IsIntegral X] [IsNormalIntegral X] [SmoothOfRelativeDimension 1 c]
  [IsProper c] [GeometricallyConnected c] [IsOpenImmersion j]
  [IsAlgClosure E κ] [IsSepClosure E κ] [FiniteDimensional k F] [IsAlgClosure F κ]
  [IsSepClosure F κ] in
/-- Original nested covering-field embeddings act on the same ambient
closure through their actual function-field inclusion. -/
theorem constantCoverSource_scalarTower :
    let : Algebra (WC).left.functionField Ω :=
      (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
    let : Algebra (WF).left.functionField Ω :=
      (constantCoverSourceEmbedding k κ F c j Ω).toAlgebra
    let : Algebra (WC).left.functionField (WF).left.functionField :=
      finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk rEF)
    IsScalarTower (WC).left.functionField (WF).left.functionField Ω := by
  intro aE aF aEF
  let pE := (WC).left.fromSpecStalk (genericPoint (WC).left)
  let pF := (WF).left.fromSpecStalk (genericPoint (WF).left)
  have hfield :
      Spec.map (CommRingCat.ofHom (algebraMap (WC).left.functionField (WF).left.functionField)) ≫
          pE = pF ≫ rEF :=
    Spec_functionFieldMap_fromSpecStalk rEF
      (finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk rEF))
  apply IsScalarTower.of_algebraMap_eq'
  have hs : Spec.map (CommRingCat.ofHom (algebraMap (WC).left.functionField Ω)) =
      Spec.map (CommRingCat.ofHom ((algebraMap (WF).left.functionField Ω).comp
        (algebraMap (WC).left.functionField (WF).left.functionField))) := by
    apply (cancel_mono pE).mp
    calc
      Spec.map (CommRingCat.ofHom (algebraMap (WC).left.functionField Ω)) ≫ pE = xE :=
        constantCoverSourceEmbedding_spec k κ E c j Ω
      _ = xF ≫ rEF := (arithmeticConstantFieldLift_inclusion k κ E F hEF fC xC).symm
      _ = (Spec.map (CommRingCat.ofHom (algebraMap (WF).left.functionField Ω)) ≫ pF) ≫
          rEF := congrArg (fun t => t ≫ rEF)
            (constantCoverSourceEmbedding_spec k κ F c j Ω).symm
      _ = Spec.map (CommRingCat.ofHom (algebraMap (WF).left.functionField Ω)) ≫
          (Spec.map (CommRingCat.ofHom
            (algebraMap (WC).left.functionField (WF).left.functionField)) ≫ pE) :=
        (Category.assoc _ pF rEF).trans
          (congrArg (fun t => Spec.map
            (CommRingCat.ofHom (algebraMap (WF).left.functionField Ω)) ≫ t) hfield.symm)
      _ = Spec.map (CommRingCat.ofHom ((algebraMap (WF).left.functionField Ω).comp
          (algebraMap (WC).left.functionField (WF).left.functionField))) ≫ pE := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- Native absolute transfer of the actual two covering fields descends
to native tame transfer of the same original constant covers. The actual
source embeddings, selected points and Galois property are all supplied by
the original constant-cover geometry. -/
theorem constantCoverTameTransfer_nativeAbsolute :
    let K := (WC).left.functionField
    let L := (WF).left.functionField
    let : Algebra K Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
    let : Algebra L Ω := (constantCoverSourceEmbedding k κ F c j Ω).toAlgebra
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk rEF)
    have : IsScalarTower K L Ω := constantCoverSource_scalarTower k κ E c j Ω F hEF
    have : FiniteDimensional K L :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk rEF)
    have : _root_.IsGalois K L :=
      isGalois_functionField_of_isGalois_finiteEtale (FiniteEtale.mk rEF)
        (constantIntermediatePullback_isGalois k κ E fC xC F hEF)
    have : IsSepClosure K Ω := constantCoverSource_isSepClosure k κ E c j Ω
    have : IsSepClosure L Ω := constantCoverSource_isSepClosure k κ F c j Ω
    let pE := (WC).left.fromSpecStalk (genericPoint (WC).left)
    let pF := (WF).left.fromSpecStalk (genericPoint (WF).left)
    have hE : ξ K Ω ≫ pE = xE := constantCoverSourceEmbedding_spec k κ E c j Ω
    have hF : ξ L Ω ≫ pF = xF := constantCoverSourceEmbedding_spec k κ F c j Ω
    ∀ (eK : SeparableClosure K ≃ₐ[K] Ω) (eL : SeparableClosure L ≃ₐ[L] Ω)
      (a : LocalClassFieldTheory.localAbsoluteAbelianProfinite K),
    constantCoverTameTransfer k κ E c j Ω F hEF
        (TopologicalAbelianization.map (tameProjection cE jE xE)
          (hE ▸ nativeSourceAbelianHomOfClosure pE eK a)) =
      TopologicalAbelianization.map (tameProjection cF jF xF)
        (hF ▸ nativeSourceAbelianHomOfClosure pF eL
          (FunctionField.nativeAbsoluteTransferOfEmbedding K L
            (coverSourceNativeEmbedding K L Ω eK) a)) := by
  intro K L aE aF aEF hEFΩ hfinite hGalois hsepE hsepF pE pF hE hF eK eL a
  let M := nativeConstantCoverNestedSubgroup k κ E fC xC F
  let eW := nativeConstantCoverNestedGroupEquiv k κ E fC xC F hEF
  let W : FiniteEtale (WC).left := FiniteEtale.mk rEF
  have hIntegral : IsIntegral W.left := constantBaseChangeCompactification_isIntegral k F fC
  have hNormal : IsNormalIntegral W.left :=
    constantBaseChangeCompactification_isNormalIntegral k F fC
  have hDominant : IsDominant pF :=
    AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint (WF).left
  have hPreimmersion : IsPreimmersion pF := inferInstanceAs
    (IsPreimmersion ((WF).left.fromSpecStalk (genericPoint (WF).left)))
  have hsource := @nativeAbsoluteTransfer_at_cover_points K L Ω
    inferInstance inferInstance inferInstance aEF aE aF hEFΩ hfinite hGalois hsepE hsepF
    inferInstance eK (WC).left inferInstance inferInstance W hIntegral hNormal
    pE inferInstance inferInstance pF hDominant hPreimmersion eL xE xF hE hF
    (arithmeticConstantFieldLift_inclusion k κ E F hEF fC xC) M eW
    (nativeConstantCoverNestedGroupEquiv_coe k κ E fC xC F hEF) a
  have hprojection := constantCoverTameTransfer_projection k κ E c j Ω F hEF
    (hE ▸ nativeSourceAbelianHomOfClosure pE eK a)
  exact hprojection.trans
    (congrArg (TopologicalAbelianization.map (tameProjection cF jF xF)) hsource.symm)

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- Abelianizing the original native covering inclusion gives the literal
inclusion of its original arithmetic preimages. -/
theorem constantCoverTameInclusion_abelian_preimage (z : TopologicalAbelianization TF) :
    TopologicalAbelianization.congr IE
        (TopologicalAbelianization.map (constantCoverTameInclusion k κ E c j Ω F hEF) z) =
      TopologicalAbelianization.map sEF (TopologicalAbelianization.congr IF z) := by
  obtain ⟨a, rfl⟩ := TopologicalAbelianization.surjective_mk TF z
  rw [TopologicalAbelianization.map_apply_mk, TopologicalAbelianization.congr_apply_mk,
    TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.map_apply_mk]
  exact congrArg (TopologicalAbelianization.mk HC)
    (constantCoverTameInclusion_preimage k κ E c j Ω F hEF a)

end NestedConstants

end NativeTameConstantCover

end EtaleFundamentalGroups.Tame
