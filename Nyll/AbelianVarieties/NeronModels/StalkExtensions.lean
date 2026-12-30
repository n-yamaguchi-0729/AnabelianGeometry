/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Set
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.NeronModels.Differentials.ComponentData
public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.LocalGeometry.Normality
public import Nyll.SchemeTheory.BaseChange.PullbackBaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Variety
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Local extension comparisons at model stalks

Specializations in a fiber product, generic-fiber images, and smooth codimension-one
stalks provide the local comparisons used to extend translations between models.
-/

@[expose] public section

section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u

theorem exists_specializes_fst_eq_snd_eq_of_specializes_snd
    {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (θ : ↑(pullback f f)) (hθ : f.base ((pullback.fst f f).base θ) = IsLocalRing.closedPoint R)
    (y : X) (hy : y ⤳ (pullback.snd f f).base θ) (hys : f.base y = IsLocalRing.closedPoint R) :
    ∃ θ' : ↑(pullback f f), θ' ⤳ θ ∧ (pullback.fst f f).base θ' = (pullback.fst f f).base θ ∧
      (pullback.snd f f).base θ' = y := by
  let a := (pullback.fst f f) θ
  let i := X.fromSpecResidueField a
  let j := (Spec (.of R)).fromSpecResidueField (f a)
  let k := Spec.map (f.residueFieldMap a)
  have hk : i ≫ f = k ≫ j := (f.SpecMap_residueFieldMap_fromSpecResidueField a).symm
  have : Flat k := by
    unfold k
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField _) _
  let embed := pullback.map (i ≫ f) f f f i (𝟙 X) (𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let project := pullback.map (i ≫ f) f j f k (𝟙 X) (𝟙 _) ((Category.comp_id _).trans hk)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : Flat project := MorphismProperty.pullbackMap (P := @Flat) (inferInstance : Flat k)
    (inferInstance : Flat (𝟙 X)) hk (Category.id_comp _).symm
  have second : project ≫ pullback.snd j f = embed ≫ pullback.snd f f := by
    simp only [project, embed, pullback.map, pullback.lift_snd]
  obtain ⟨t, ht⟩ : θ ∈ Set.range embed.base := by
    unfold embed
    rw [Scheme.Pullback.range_map]
    exact ⟨(Scheme.range_fromSpecResidueField a).ge (Set.mem_singleton a), _, rfl⟩
  obtain ⟨b, hb⟩ : y ∈ Set.range (pullback.snd j f).base := by
    unfold j
    rw [Scheme.Pullback.range_snd, Set.mem_preimage, Scheme.range_fromSpecResidueField]
    exact hys.trans hθ.symm
  have lift : b ⤳ project t := by
    rw [← (pullback.snd j f).isEmbedding.isInducing.specializes_iff, hb,
      ← Scheme.Hom.comp_apply, second, Scheme.Hom.comp_apply, ht]
    exact hy
  obtain ⟨q, hq, eq⟩ := Flat.generalizingMap project lift
  refine ⟨embed q, ?_, ?_, ?_⟩
  · rw [← ht]
    exact hq.map embed.continuous
  · rw [← Scheme.Hom.comp_apply, show embed ≫ pullback.fst f f =
        pullback.fst (i ≫ f) f ≫ i from pullback.lift_fst _ _ _, Scheme.Hom.comp_apply]
    exact (Scheme.range_fromSpecResidueField a).le ⟨_, rfl⟩
  · rw [← Scheme.Hom.comp_apply, ← second, Scheme.Hom.comp_apply, eq, hb]

end NeronModelInfra
end

section

namespace NeronModelInfra

universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Topology
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (range_specGenericFibreInclusion)

theorem isIso_stalkMap_imageInc_fst_of_fst_eq
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK)
        (_he₁ : IsOpenImmersion e₁.val)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.val)
    [IsIntegral Y₁]
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (δ : pullback e₁.val e₂.val ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.val e₂.val ≫ pullback.fst f₁
        (specGenericFibreInclusion R K))
    (_hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.val e₂.val ≫ pullback.fst f₂
        (specGenericFibreInclusion R K))
    (η : ↥δ.image) (hη₁ : (pullback.fst f₁ f₂).base (δ.imageι.base η) = ξ₁) :
    IsIso ((δ.imageι ≫ pullback.fst f₁ f₂).stalkMap η) := by
  have : Smooth f₁ := hf₁.1
  have : IsSeparated f₂ := hf₂.2.1
  let p := pullback.fst f₁ f₂
  have : IsOpenImmersion (δ ≫ p) := by unfold p; rw [hδ₁]; infer_instance
  have : QuasiCompact (δ ≫ p) := by unfold p; rw [hδ₁]; infer_instance
  have : IsImmersion δ := IsImmersion.of_comp δ p
  have : QuasiCompact δ := QuasiCompact.of_comp δ p
  have : Nonempty ↥(pullback e₁.val e₂.val) := by
    have support : δ.imageι η ∈ closure (Set.range δ) := by
      rw [← Scheme.Hom.support_ker, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨η, rfl⟩
    obtain ⟨_, x, _⟩ := closure_nonempty_iff.mp (Set.nonempty_of_mem support)
    exact ⟨x⟩
  have : IsIntegral (pullback e₁.val e₂.val) := isIntegral_of_isOpenImmersion (δ ≫ p)
  have : IsIntegral δ.image := δ.isIntegral_image
  let π := δ.imageι ≫ p
  have : IsOpenImmersion (δ.toImage ≫ π) := by
    unfold π
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    infer_instance
  have point : π η = ξ₁ := hη₁
  obtain ⟨_, hdvr⟩ := Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R f₁ (π η)
    (by rw [point, hξ₁]) (fun y hy eq => (hy.antisymm (by rw [point]; exact hξ₁gen y eq)).eq)
  refine Scheme.Hom.isIso_stalkMap_of_isIso_stalkMap_genericPoint π ?_ ?_ η
  · rw [← genericPoint_eq_of_isOpenImmersion δ.toImage]
    exact genericPoint_eq_of_isOpenImmersion (δ.toImage ≫ π)
  · rw [← genericPoint_eq_of_isOpenImmersion δ.toImage]
    have iso : IsIso ((δ.toImage ≫ π).stalkMap (genericPoint ↥(pullback e₁.val e₂.val))) :=
      inferInstance
    rw [Scheme.Hom.stalkMap_comp] at iso
    exact (isIso_comp_right_iff _ _).mp iso

end NeronModelInfra
end

section

namespace NeronModelInfra

universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Topology
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (range_specGenericFibreInclusion)

/-- A graph over an open locus is closed over that locus if the projection is separated. -/
private lemma graph_locus {A B C : Scheme.{u}} (g : A ⟶ B) (p : B ⟶ C)
    [IsSeparated p] [IsOpenImmersion (g ≫ p)] {x : B} (hx : x ∈ closure (Set.range g))
    (hp : p x ∈ Set.range (g ≫ p)) : x ∈ Set.range g := by
  let j := pullback.fst p (g ≫ p)
  let s : A ⟶ pullback p (g ≫ p) := pullback.lift g (𝟙 A) (Category.id_comp (g ≫ p)).symm
  have section_eq : s ≫ pullback.snd p (g ≫ p) = 𝟙 A := pullback.lift_snd _ _ _
  have : IsClosedImmersion (s ≫ pullback.snd p (g ≫ p)) := by rw [section_eq]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s (pullback.snd p (g ≫ p))
  have sj : s ≫ j = g := pullback.lift_fst _ _ _
  have image : j ⁻¹' Set.range g = Set.range s := by
    have eq : j '' Set.range s = Set.range g := by
      rw [← Set.range_comp]
      change Set.range (s ≫ j) = _
      rw [sj]
    rw [← eq, Set.preimage_image_eq _ j.isOpenEmbedding.injective]
  obtain ⟨y, rfl⟩ : x ∈ Set.range j := by
    unfold j
    rw [Scheme.Pullback.range_fst]
    exact hp
  change y ∈ j ⁻¹' closure (Set.range g) at hx
  change y ∈ j ⁻¹' Set.range g
  rwa [j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous,
    image, s.isClosedEmbedding.isClosed_range.closure_eq, ← image] at hx

theorem isOpenImmersion_toImage_and_range_toImage_and_range_imageInc_of_genericFibre
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (_hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK)
        (_he₁ : IsOpenImmersion e₁.val)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.val)
    (δ : pullback e₁.val e₂.val ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.val e₂.val ≫ pullback.fst f₁
        (specGenericFibreInclusion R K))
    (_hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.val e₂.val ≫ pullback.fst f₂
        (specGenericFibreInclusion R K)) :
    IsOpenImmersion δ.toImage ∧
      Set.range δ.toImage.base =
        {d | f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base d)) ≠ IsLocalRing.closedPoint R} ∧
      Set.range δ.imageι.base = closure (Set.range δ.base) := by
  let p := pullback.fst f₁ f₂
  have : IsSeparated f₂ := hf₂.2.1
  have : IsOpenImmersion (δ ≫ p) := by unfold p; rw [hδ₁]; infer_instance
  have : QuasiCompact (δ ≫ p) := by unfold p; rw [hδ₁]; infer_instance
  have : IsImmersion δ := IsImmersion.of_comp δ p
  have : QuasiCompact δ := QuasiCompact.of_comp δ p
  have supp : Set.range δ.imageι.base = closure (Set.range δ.base) := by
    change Set.range δ.ker.subschemeι = closure (Set.range δ)
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  have domain : Set.range (δ ≫ p).base = {z | f₁ z ≠ IsLocalRing.closedPoint R} := by
    unfold p
    rw [hδ₁]
    change Set.range ((pullback.fst f₁ (specGenericFibreInclusion R K)).base ∘
      (pullback.fst e₁.val e₂.val).base) = _
    rw [(pullback.fst e₁.val e₂.val).surjective.range_comp, Scheme.Pullback.range_fst,
      range_specGenericFibreInclusion R K]
    rfl
  refine ⟨inferInstance, ?_, supp⟩
  ext d
  change d ∈ Set.range δ.toImage.base ↔ p (δ.imageι d) ∈ {z | f₁ z ≠ IsLocalRing.closedPoint R}
  rw [← domain]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [← Scheme.Hom.comp_apply δ.toImage δ.imageι, Scheme.Hom.toImage_imageι]
    rfl
  · intro h
    obtain ⟨x, hx⟩ := graph_locus δ p (supp.le ⟨d, rfl⟩) h
    refine ⟨x, δ.imageι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
    exact hx

end NeronModelInfra
end

section

namespace NeronModelInfra

universe u
open CategoryTheory AlgebraicGeometry

theorem exists_algHom_comap_maximalIdeal_eq_primeIdealOf_of_apply_closedPoint_mem
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (R' : Type u) [CommRing R'] [IsLocalRing R'] [Algebra R R']
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f)
    (U : X.Opens) (hU : IsAffineOpen U) (hxU : x.val (IsLocalRing.closedPoint R') ∈ U) :
    let _alg : Algebra R Γ(X, U) :=
      ((X.presheaf.map (homOfLE le_top).op).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra
    ∃ c : Γ(X, U) →ₐ[R] R',
      (IsLocalRing.maximalIdeal R').comap c = (hU.primeIdealOf ⟨x.val
          (IsLocalRing.closedPoint R'), hxU⟩).asIdeal := by
  intro sectionAlg
  have inside : Set.range x.val.base ⊆ Set.range hU.fromSpec.base := by
    rw [hU.range_fromSpec]
    rintro _ ⟨q, rfl⟩
    exact (IsLocalRing.specializes_closedPoint q).mem_open (x.val ⁻¹ᵁ U).isOpen hxU
  obtain ⟨c, hc⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec x.val inside)
  have fac : Spec.map c ≫ hU.fromSpec = x.val := by
    rw [hc, IsOpenImmersion.lift_fac]
  have scalar : CommRingCat.ofHom (algebraMap R Γ(X, U)) ≫ c =
      CommRingCat.ofHom (algebraMap R R') := by
    apply Spec.map_injective
    have eq : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ f :=
      Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp f hU
    rw [Spec.map_comp, eq, ← Category.assoc, fac, x.property]
  refine ⟨{ c.hom with commutes' := ConcreteCategory.congr_hom scalar }, ?_⟩
  let q := (Spec.map c) (IsLocalRing.closedPoint R')
  have point : (⟨x.val (IsLocalRing.closedPoint R'), hxU⟩ : U) =
      ⟨hU.fromSpec q, by
        rw [← SetLike.mem_coe, ← hU.range_fromSpec]
        exact ⟨q, rfl⟩⟩ := by
    apply Subtype.ext
    exact congrArg (fun g : Spec (.of R') ⟶ X => g (IsLocalRing.closedPoint R')) fac.symm
  have hq : hU.primeIdealOf ⟨x.val (IsLocalRing.closedPoint R'), hxU⟩ = q := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hU.fromSpec_primeIdealOf, point]
  rw [hq]
  rfl

end NeronModelInfra
end

section

namespace NeronModelInfra

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Topology

/-- Smoothness of the stalk algebra presented by a factorization of the structural map. -/
theorem formallySmooth_stalk_of_smooth
    {R : Type u} [CommRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (y : Y) [a : Algebra R (Y.presheaf.stalk y)]
    (h : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) :
    Algebra.FormallySmooth R (Y.presheaf.stalk y) := by
  have eq : a = stalkAlgebra f y := by
    apply Algebra.algebra_ext
    intro r
    exact congrArg (fun φ : CommRingCat.of R ⟶ Y.presheaf.stalk y => φ.hom r)
      (Spec.map_injective (h.symm.trans
        (fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f y)))
  rw [eq]
  exact (SchemeTheory.LocalGeometry.SmoothnessDefect.mem_smoothLocus_iff f y).mp
    (by rw [f.smoothLocus_eq_top]; trivial)

/-- For an index-one local map the residue extension is a base change. -/
private theorem smooth_residue_of_map_maximalIdeal
    (R O : Type u) [CommRing R] [IsLocalRing R] [CommRing O] [IsLocalRing O]
    [Algebra R O] [IsLocalHom (algebraMap R O)] [Algebra.FormallySmooth R O]
    (h : (maximalIdeal R).map (algebraMap R O) = maximalIdeal O) :
    Algebra.FormallySmooth (ResidueField R) (ResidueField O) := by
  let J := (maximalIdeal R).map (algebraMap R O)
  have base : Algebra.FormallySmooth (R ⧸ maximalIdeal R) (O ⧸ J) :=
    Algebra.FormallySmooth.of_equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor O (maximalIdeal R)).symm
  let : Algebra (ResidueField R) (O ⧸ J) :=
    (inferInstance : Algebra (R ⧸ maximalIdeal R) (O ⧸ J))
  have : Algebra.FormallySmooth (ResidueField R) (O ⧸ J) := base
  let eR : (O ⧸ J) ≃+* ResidueField O := Ideal.quotEquivOfEq h
  let e : (O ⧸ J) ≃ₐ[ResidueField R] ResidueField O :=
    AlgEquiv.ofCommutes (e := eR) (by
      intro x
      obtain ⟨r, rfl⟩ := residue_surjective x
      rw [ResidueField.algebraMap_residue]
      exact Ideal.quotEquivOfEq_mk h (algebraMap R O r))
  exact Algebra.FormallySmooth.of_equiv e

theorem isIndexOneExtension_stalk_of_smooth_of_forall_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z]
    (ζ : Z) (hζ : z.base ζ = IsLocalRing.closedPoint R)
    (hgen : ∀ y : Z, y ⤳ ζ → z.base y = IsLocalRing.closedPoint R → y = ζ)
    [Algebra R (Z.presheaf.stalk ζ)]
    (halg : Z.fromSpecStalk ζ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap R
        (Z.presheaf.stalk ζ)))) :
    ∃ (_ : IsDomain (Z.presheaf.stalk ζ)) (_ : IsDiscreteValuationRing (Z.presheaf.stalk ζ))
      (_ : IsLocalHom (algebraMap R (Z.presheaf.stalk ζ))),
      IsIndexOneExtension R (Z.presheaf.stalk ζ) := by
  obtain ⟨domain, dvr⟩ :=
    Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R z ζ hζ hgen
  let O := Z.presheaf.stalk ζ
  obtain ⟨π, prime⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨ne, hp⟩ := Smooth.algebraMap_stalk_ne_zero_and_isPrime_span_of_apply_eq_closedPoint
    π prime.maximalIdeal_eq z ζ hζ halg
  have mapped : (maximalIdeal R).map (algebraMap R O) = maximalIdeal O := by
    rw [prime.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    exact eq_maximalIdeal (hp.isMaximal (Ideal.span_singleton_eq_bot.not.mpr ne))
  have localMap : IsLocalHom (algebraMap R O) := by
    refine ⟨fun r hr => by
      by_contra nr
      have mem := Ideal.mem_map_of_mem (algebraMap R O) ((mem_maximalIdeal r).mpr nr)
      rw [mapped] at mem
      exact (mem_maximalIdeal _).mp mem hr⟩
  have : Algebra.FormallySmooth R O := formallySmooth_stalk_of_smooth z ζ halg
  exact ⟨domain, dvr, localMap, mapped, smooth_residue_of_map_maximalIdeal R O mapped⟩

end NeronModelInfra
end

section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GoodReductionJacobian (RelativeGroupLaw)

universe u

/-- Evaluate a product using the two component morphisms, independently of
which commuting triangles were used to package them. -/
private theorem evaluateProduct {K : Type u} [Field K] {G T S : Scheme.{u}}
    {g : G ⟶ Spec (.of K)} (L : RelativeGroupLaw K g)
    {t : T ⟶ Spec (.of K)} {s : S ⟶ Spec (.of K)} {a b : SchemeHomOver t g}
    {x y : SchemeHomOver s g} {q : S ⟶ T} (hx : q ≫ a.val = x.val) (hy : q ≫ b.val = y.val) :
    q ≫ (L.mul t a b).val = (L.mul s x y).val := by
  have nat := congrArg Subtype.val (L.mul_natural t (q ≫ t) q rfl a b)
  refine nat.trans ?_
  apply L.mul_val_congr
  · exact hx
  · exact hy

/-- Over the generic point, replacing the second factor by an open chart
gives an open chart of the product. -/
private theorem genericProductChart {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {Z X G : Scheme.{u}} (z : Z ⟶ Spec (.of R)) (f : X ⟶ Spec (.of R))
    {g : G ⟶ Spec (.of K)}
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) g)
    [IsOpenImmersion e.val] :
    let j := specGenericFibreInclusion R K
    ∃ c : pullback (pullback.fst z f ≫ z) j ⟶ pullback (pullback.snd z j) g,
      IsOpenImmersion c ∧
      c ≫ pullback.fst _ _ =
        (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩).val ∧
      c ≫ pullback.snd _ _ =
        (genericFibreRestrict R K f (pullback.fst z f ≫ z)
          ⟨pullback.snd z f, pullback.condition.symm⟩).val ≫ e.val := by
  intro j
  let a := genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩
  let b := genericFibreRestrict R K f (pullback.fst z f ≫ z)
    ⟨pullback.snd z f, pullback.condition.symm⟩
  let h : pullback (pullback.fst z f ≫ z) j ⟶ pullback (pullback.snd z j) (pullback.snd f j) :=
    pullback.lift a.val b.val (a.property.trans b.property.symm)
  have : IsIso h := isIso_lift_baseChange_fst_baseChange_snd z f j
  let i := pullback.map (pullback.snd z j) (pullback.snd f j) (pullback.snd z j) g
    (𝟙 _) e.val (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans e.property.symm)
  have : IsOpenImmersion i := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (IsOpenImmersion.of_isIso (𝟙 (pullback z j))) ‹IsOpenImmersion e.val›
    (Category.id_comp _).symm e.property.symm
  refine ⟨h ≫ i, inferInstance, ?_, ?_⟩
  · simp only [i, h, a, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
  · simp only [i, h, b, pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

private theorem isOpenImmersion_opensRange_ι_comp_translate
    {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    [IsOpenImmersion (specGenericFibreInclusion R K)]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.val]
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R))
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (Y : Scheme.{u}) (fY : Y ⟶ Spec (CommRingCat.of R))
    (eY : SchemeHomOver (pullback.snd fY
      (specGenericFibreInclusion R K)) gK) [IsOpenImmersion eY.val]
    (U₀ : (pullback z f).Opens) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) fY)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K fY (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) eY).val =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).val)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z fY) (hv₁ : v ≫ pullback.fst z fY = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z fY = τ₀.val) :
    IsOpenImmersion
      ((pullback.fst (U₀.ι ≫ pullback.fst z f ≫ z)
          (specGenericFibreInclusion R K)).opensRange.ι ≫ v) := by
  let j := specGenericFibreInclusion R K
  let p := pullback.fst z f ≫ z
  let r := pullback.fst z fY ≫ z
  let a := pullback.map (U₀.ι ≫ p) j p j U₀.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsOpenImmersion a := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (inferInstance : IsOpenImmersion U₀.ι) (IsOpenImmersion.of_isIso (𝟙 _)) rfl
    (Category.id_comp _).symm
  let w := (genericFibreRestrict R K r (U₀.ι ≫ p) ⟨v, by
    unfold r p
    rw [← Category.assoc, hv₁, Category.assoc]⟩).val
  obtain ⟨c, hc, c₁, c₂⟩ := genericProductChart z f e
  obtain ⟨b, hb, b₁, b₂⟩ := genericProductChart z fY eY
  obtain ⟨σ, first, second⟩ := LXK.exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul
    (pullback.snd z j) uK
  have fst : w ≫ b ≫ pullback.fst _ _ = a ≫ c ≫ pullback.fst _ _ := by
    rw [b₁, c₁]
    apply (cancel_mono (pullback.fst z j)).mp
    simp only [w, a, genericFibreRestrict, pullback.map, Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [Category.assoc, hv₁, Category.assoc]
  have snd : w ≫ b ≫ pullback.snd _ _ =
      (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K fY (U₀.ι ≫ p) τ₀) eY).val := by
    rw [b₂, NeronModelInfra.schemeHomOverComp_coe, ← Category.assoc w]
    refine congrArg (· ≫ eY.val) ?_
    apply (cancel_mono (pullback.fst fY j)).mp
    simp only [w, genericFibreRestrict, Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc, hv₂]
  have factor : w ≫ b = a ≫ c ≫ σ.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, first, fst]
    · rw [Category.assoc, snd, hτ₀, Category.assoc, Category.assoc, second]
      refine congrArg (a ≫ ·) ?_
      symm
      apply evaluateProduct LXK
      · rw [← Category.assoc, c₁] ; rfl
      · exact c₂
  have : IsOpenImmersion (w ≫ b) := by rw [factor]; infer_instance
  have : IsOpenImmersion w := IsOpenImmersion.of_comp w b
  have : IsOpenImmersion (pullback.fst (U₀.ι ≫ p) j ≫ v) := by
    rw [← show w ≫ pullback.fst r j = pullback.fst (U₀.ι ≫ p) j ≫ v from
      pullback.lift_fst _ _ _]
    infer_instance
  rw [← Scheme.Hom.isoOpensRange_inv_comp_assoc (pullback.fst (U₀.ι ≫ p) j)]
  infer_instance

open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication in
/-- A flat chart meets the generic fibre above every stalk. There an
open immersion identifies local rings, hence also their fraction fields. -/
theorem fractionAtFlatChart {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {U V : Scheme.{u}} (s : U ⟶ Spec (.of R)) [Flat s] (v : U ⟶ V) (a : U)
    [IsDomain (U.presheaf.stalk a)] [IsDomain (V.presheaf.stalk (v a))]
    [IsOpenImmersion ((pullback.fst s (specGenericFibreInclusion R K)).opensRange.ι ≫ v)] :
    let : Algebra (V.presheaf.stalk (v a)) (FractionRing (U.presheaf.stalk a)) :=
      ((algebraMap _ (FractionRing (U.presheaf.stalk a))).comp (v.stalkMap a).hom).toAlgebra
    IsFractionRing (V.presheaf.stalk (v a)) (FractionRing (U.presheaf.stalk a)) := by
  intro alg
  let j := pullback.fst s (specGenericFibreInclusion R K)
  apply AlgebraicGeometry.isFractionRing_stalk_fractionRing_stalk_of_isOpenImmersion_restrict
    v a j.opensRange
  obtain ⟨b, hb, eq⟩ := Flat.generalizingMap s
    ((PrimeSpectrum.le_iff_specializes (⊥ : PrimeSpectrum R) (s a)).mp bot_le)
  refine ⟨b, ?_, hb⟩
  change b ∈ Set.range (pullback.fst s (specGenericFibreInclusion R K)).base
  rw [Scheme.Pullback.range_fst, Set.mem_preimage, eq,
    range_specGenericFibreInclusion]
  exact fun e => IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal e.symm)

theorem isFractionRing_stalk_of_genericFibreRestrict_comp_eq_mul_of_pullback_lift
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.val]
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f))
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫
        z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).val =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).val)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫
        pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.val) :
    ∃ (_ : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
      (_ : IsDomain ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩))),
      let _alg : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η,
          hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η,
            hηU⟩) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η,
            hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z T.f).presheaf.stalk (v.base ⟨η,
          hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) := by
  have : Smooth T.f := T.smooth
  have : IsOpenImmersion T.e.val := T.isOpenImmersion
  let s := U₀.ι ≫ pullback.fst z f ≫ z
  let a := (⟨η, hηU⟩ : (U₀ : Scheme.{u}))
  have dom := (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R s a).1
  have target := (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R
      (pullback.fst z T.f ≫ z) (v a)).1
  refine ⟨dom, target, ?_⟩
  intro alg
  let j := pullback.fst s (specGenericFibreInclusion R K)
  have : IsOpenImmersion (j.opensRange.ι ≫ v) :=
    isOpenImmersion_opensRange_ι_comp_translate K LXK X f e Z z uK T.Y T.f T.e U₀ τ₀ hτ₀ v hv₁ hv₂
  exact fractionAtFlatChart K s v a

end NeronModelInfra
end

section

namespace NeronModelInfra

universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Topology
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (range_specGenericFibreInclusion)
open GoodReductionJacobian

private theorem stalkSquare {U V W : Scheme.{u}} {F : Type u} [Field F] (a : U)
    (v : U ⟶ V) (q : V ⟶ W) (c : U.presheaf.stalk a ⟶ CommRingCat.of F) :
    Spec.map c ≫ U.fromSpecStalk a ≫ v ≫ q =
      Spec.map (q.stalkMap (v a) ≫ v.stalkMap a ≫ c) ≫ W.fromSpecStalk (q (v a)) := by
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]

theorem mul_pointGenericFibre_eq_pointGenericFibre_comp_chart_of_genericFibreRestrict_comp_eq_mul
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.val]
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f))
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫
        z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).val =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).val)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫
        pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.val)
    [Algebra R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)))]
    (halgZ : Z.fromSpecStalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)) ≫ z =
      Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z T.f).base
          (v.base ⟨η, hηU⟩))))))
    [Algebra R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)]
    (halgO : (U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩ ≫ (U₀.ι ≫ pullback.fst z f ≫ z) =
      Spec.map (CommRingCat.ofHom (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))))
    [Algebra R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)))]
    (halg₁ : T.Y.fromSpecStalk ((pullback.snd z T.f).base (v.base ⟨η,
        hηU⟩)) ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk
        ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))))))
    (K' F : Type u) [Field K'] [Algebra (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η,
        hηU⟩))) K'] [IsFractionRing (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η,
        hηU⟩))) K'] [Algebra R K'] [Algebra K K']
    [IsScalarTower R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η,
        hηU⟩))) K'] [IsScalarTower R K K']
    [Field F] [Algebra ((U₀ : Scheme.{u}).presheaf.stalk ⟨η,
        hηU⟩) F] [Algebra R F] [Algebra K F] [Algebra K' F] [Algebra (Z.presheaf.stalk
        ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) F]
    [IsScalarTower R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η,
        hηU⟩) F] [IsScalarTower R K F] [IsScalarTower K K' F] [IsScalarTower (Z.presheaf.stalk
        ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) K' F]
    (hRO : (algebraMap (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) F) =
      (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F).comp ((v.stalkMap ⟨η,
          hηU⟩).hom.comp
        ((pullback.fst z T.f).stalkMap (v.base ⟨η, hηU⟩)).hom))
    [Algebra (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η,
        hηU⟩))) F] [IsScalarTower R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η,
        hηU⟩))) F]
    (hτF : (algebraMap (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))) F) =
      (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F).comp ((v.stalkMap ⟨η,
          hηU⟩).hom.comp
        ((pullback.snd z T.f).stalkMap (v.base ⟨η, hηU⟩)).hom)) :
    (LXK.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
        ⟨Spec.map (CommRingCat.ofHom (algebraMap K' F)) ≫
            (NeronModelInfra.schemeHomOverComp
              (pointGenericFibre (K := K) (K' := K')
                (⟨Z.fromSpecStalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)), halgZ⟩ :
                  SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk
                      ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)))))) z)) uK).val, by
          rw [Category.assoc, (NeronModelInfra.schemeHomOverComp _ uK).property, ← Spec.map_comp,
              ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq]⟩
        (NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨(U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩, halgO⟩ :
              SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R
                  ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))) (U₀.ι ≫ pullback.fst z f ≫ z)))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U₀.ι ≫ pullback.fst z f ≫ z)
              ⟨U₀.ι ≫ pullback.snd z f, by rw [Category.assoc, ← pullback.condition]⟩) e))).val =
      (NeronModelInfra.schemeHomOverComp
        (pointGenericFibre (K := K) (K' := F)
          (⟨T.Y.fromSpecStalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)), halg₁⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk
                ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)))))) T.f))
        T.e).val := by
  let a := (⟨η, hηU⟩ : (U₀ : Scheme.{u}))
  let p := pointGenericFibre (K := K) (K' := F)
    (⟨(U₀ : Scheme.{u}).fromSpecStalk a, halgO⟩ :
      SchemeHomOver (Spec.map (CommRingCat.ofHom
        (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk a)))) (U₀.ι ≫ pullback.fst z f ≫ z))
  let j := specGenericFibreInclusion R K
  have stalk {W : Scheme.{u}} (q : pullback z T.f ⟶ W)
      [Algebra (W.presheaf.stalk (q (v a))) F]
      (eq : algebraMap (W.presheaf.stalk (q (v a))) F =
        (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk a) F).comp
          ((v.stalkMap a).hom.comp (q.stalkMap (v a)).hom)) :
      p.val ≫ pullback.fst _ _ ≫ v ≫ q =
        Spec.map (CommRingCat.ofHom (algebraMap (W.presheaf.stalk (q (v a))) F)) ≫
          W.fromSpecStalk (q (v a)) := by
    unfold p
    rw [← Category.assoc, pointGenericFibre_coe_comp_fst, eq]
    exact stalkSquare (U := (U₀ : Scheme.{u})) (F := F) a v q
      (CommRingCat.ofHom (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk a) F))
  have zPoint := stalk (pullback.fst z T.f) hRO
  have yPoint := stalk (pullback.snd z T.f) hτF
  rw [hv₁] at zPoint
  rw [hv₂] at yPoint
  refine Eq.trans ?_ ((congrArg (p.val ≫ ·) hτ₀.symm).trans ?_)
  · symm
    rw [← Category.assoc]
    apply evaluateProduct LXK
    · simp only [NeronModelInfra.schemeHomOverComp_coe, ← Category.assoc]
      refine congrArg (· ≫ uK.val) ?_
      apply (cancel_mono (pullback.fst z j)).mp
      simp only [Category.assoc, genericFibreRestrict, pullback.map]
      erw [pullback.lift_fst, pullback.lift_fst_assoc]
      conv_rhs =>
        rw [pointGenericFibre_coe_comp_fst, ← Category.assoc,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
      rw [Category.assoc _ U₀.ι]
      exact zPoint
    · simp only [NeronModelInfra.schemeHomOverComp_coe, ← Category.assoc]
      refine congrArg (· ≫ e.val) ?_
      apply (cancel_mono (pullback.fst f j)).mp
      simp only [Category.assoc, genericFibreRestrict, pullback.map]
      erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
  · simp only [NeronModelInfra.schemeHomOverComp_coe, ← Category.assoc]
    refine congrArg (· ≫ T.e.val) ?_
    apply (cancel_mono (pullback.fst T.f j)).mp
    rw [Category.assoc, genericFibreRestrict_coe_comp_fst, pointGenericFibre_coe_comp_fst]
    exact yPoint

end NeronModelInfra
end
