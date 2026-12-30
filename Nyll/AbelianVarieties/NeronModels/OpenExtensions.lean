/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Topology.Sober
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.AbelianVarieties.NeronModels.GenericFibre
public import Nyll.SchemeTheory.Morphisms.OpenImmersionCriteria
public import Nyll.AlgebraicCurves.Geometry.Schemes.FunctionFields.PartialMapMemDomainToRationalMap
import Nyll.AbelianVarieties.NeronModels.LocalExtensionCharts
import StacksFrontier.Topology.Sober.Generization
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.ResidueFieldOpenImmersion

/-! # Extending generic maps on an open

A proper target by itself forms a family catching valued points. Apply local spreading
to this family. For gluing, index the cover by all solutions and compare them on
overlaps by injectivity of generic restriction. The generic open itself is a solution.
-/

@[expose] public section

namespace NeronModelInfra

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (range_specGenericFibreInclusion)

section Proper

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

private noncomputable def singleChart :
    ModelFamily R K (pullback.snd f (specGenericFibreInclusion R K)) where
  ι := PUnit.{u+1}
  X _ := X
  str _ := f
  chart _ := ⟨𝟙 _, Category.id_comp _⟩
  isOpenImmersion_chart _ := inferInstanceAs
    (IsOpenImmersion (𝟙 (pullback f (specGenericFibreInclusion R K))))

private theorem singleChart_catches [IsProper f] :
    (singleChart K f).CatchesIndexOnePoints := by
  intro A _ _ _ _ _ L _ _ _ _ _ _ _ _ a
  have criterion : ValuativeCriterion.Existence f :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed f)).1
  let top := a.val ≫ pullback.fst f (specGenericFibreInclusion R K)
  let square : ValuativeCommSq f :=
    ⟨A, L, top, Spec.map (CommRingCat.ofHom (algebraMap R A)), ⟨by
      unfold top
      rw [Category.assoc, pullback.condition, ← Category.assoc, a.property,
        specGenericFibreInclusion_eq, specMap_algebraMap_comp_specMap_algebraMap R K A L]⟩⟩
  obtain ⟨lift⟩ := (criterion square).exists_lift
  let x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R A))) f :=
    ⟨lift.l, lift.fac_right⟩
  refine ⟨PUnit.unit, x, Subtype.ext ?_⟩
  change (pointGenericFibre (K := K) (K' := L) x).val ≫ 𝟙 _ = a.val
  rw [Category.comp_id, ← cancel_mono (pullback.fst f (specGenericFibreInclusion R K)),
    pointGenericFibre_coe_comp_fst]
  exact lift.fac_left

end Proper

theorem exists_nhds_extension_of_isProper_of_smooth
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (η : T) (hηs : t.base η = IsLocalRing.closedPoint R)
    (hgen : ∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) :
    ∃ (U : T.Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ t) f),
      (genericFibreRestrict R K f (U.ι ≫ t) g).val =
        pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.val := by
  obtain ⟨i, U, hU, g, he⟩ := exists_nhds_extension_chart_of_catchesIndexOnePoints K
    (singleChart K f) (fun _ => inferInstanceAs (LocallyOfFiniteType f))
    (singleChart_catches K f) t uK η hηs hgen
  refine ⟨U, hU, g, ?_⟩
  rw [schemeHomOverComp_coe] at he
  exact (Category.comp_id _).symm.trans he

theorem exists_nhds_extension_of_isIso_stalkMap_imageInc_fst
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK)
        (_he₁ : IsOpenImmersion e₁.val)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (_he₂ : IsIso e₂.val)
    (ξ₁ : ↥Y₁) (_hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (δ : pullback e₁.val e₂.val ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.val e₂.val ≫ pullback.fst f₁
        (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.val e₂.val ≫ pullback.fst f₂
        (specGenericFibreInclusion R K))
    (hopen : IsOpenImmersion δ.toImage)
    (hlocus : Set.range δ.toImage.base =
      {d | f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base d)) ≠ IsLocalRing.closedPoint R})
    (η : ↥δ.image) (hη₁ : (pullback.fst f₁ f₂).base (δ.imageι.base η) = ξ₁)
    (hiso : IsIso ((δ.imageι ≫ pullback.fst f₁ f₂).stalkMap η)) :
    ∃ (U : Y₁.Opens) (_ : ξ₁ ∈ U) (u : SchemeHomOver (U.ι ≫ f₁) f₂),
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).val ≫ e₂.val =
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).val ≫ e₁.val := by
  have : LocallyOfFiniteType f₁ := hf₁.2.2.1
  have : LocallyOfFiniteType f₂ := hf₂.2.2.1
  have : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  let π := δ.imageι ≫ pullback.fst f₁ f₂
  have : LocallyOfFiniteType π := by unfold π; infer_instance
  obtain ⟨W, hW, hi⟩ := AlgebraicGeometry.exists_isOpenImmersion_of_isIso_stalkMap π η hiso
  let j := W.ι ≫ π
  have : IsOpenImmersion j := hi
  let U := j.opensRange
  let s := j.isoOpensRange.inv ≫ W.ι
  have hs : s ≫ π = U.ι := (Category.assoc _ _ _).trans (Scheme.Hom.isoOpensRange_inv_comp j)
  let u : SchemeHomOver (U.ι ≫ f₁) f₂ := ⟨s ≫ δ.imageι ≫ pullback.snd f₁ f₂, by
    rw [Category.assoc s, Category.assoc δ.imageι, ← pullback.condition, ← Category.assoc δ.imageι]
    exact (Category.assoc s π f₁).symm.trans (congrArg (· ≫ f₁) hs)⟩
  refine ⟨U, ⟨⟨η, hW⟩, hη₁⟩, u, ?_⟩
  let p := pullback.fst (U.ι ≫ f₁) (specGenericFibreInclusion R K)
  have onGeneric : Set.range (p ≫ s).base ⊆ Set.range δ.toImage.base := by
    rw [hlocus]
    rintro _ ⟨q, rfl⟩
    have base : (p ≫ s) ≫ π ≫ f₁ =
        pullback.snd (U.ι ≫ f₁) (specGenericFibreInclusion R K) ≫
          specGenericFibreInclusion R K := by
      rw [Category.assoc, ← Category.assoc s, hs]
      exact pullback.condition
    change f₁.base (π.base ((p ≫ s).base q)) ≠ IsLocalRing.closedPoint R
    exact (range_specGenericFibreInclusion R K).subset ⟨_,
      congrArg (fun a : pullback (U.ι ≫ f₁) (specGenericFibreInclusion R K) ⟶
        Spec (CommRingCat.of R) => a.base q) base.symm⟩
  let l := IsOpenImmersion.lift δ.toImage (p ≫ s) onGeneric
  have fac : l ≫ δ = (p ≫ s) ≫ δ.imageι := by
    have hl : l ≫ δ.toImage = p ≫ s := IsOpenImmersion.lift_fac _ _ _
    rw [← hl, Category.assoc, Scheme.Hom.toImage_imageι]
  have first : (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).val =
      l ≫ pullback.fst e₁.val e₂.val := by
    rw [← cancel_mono (pullback.fst f₁ (specGenericFibreInclusion R K)),
      genericFibreRestrict_coe_comp_fst, Category.assoc l, ← hδ₁, ← Category.assoc l, fac,
      Category.assoc, Category.assoc]
    exact congrArg (p ≫ ·) hs.symm
  have second : (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).val =
      l ≫ pullback.snd e₁.val e₂.val := by
    rw [← cancel_mono (pullback.fst f₂ (specGenericFibreInclusion R K)),
      genericFibreRestrict_coe_comp_fst, Category.assoc l, ← hδ₂, ← Category.assoc l, fac,
      Category.assoc, Category.assoc]
  rw [first, second, Category.assoc, Category.assoc, pullback.condition]

section Glue

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
  {X T : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {t : T ⟶ Spec (CommRingCat.of R)}
  (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
    (pullback.snd f (specGenericFibreInclusion R K)))

private noncomputable abbrev onOpen (U : T.Opens) :=
  (genericFibreRestrict R K t (U.ι ≫ t) ⟨U.ι, rfl⟩).val ≫ uK.val

private theorem onOpen_eq (U : T.Opens) : onOpen uK U =
    pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t (specGenericFibreInclusion R K)
      U.ι (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
        ≫ uK.val :=
  congrArg (· ≫ uK.val) (genericFibreRestrict_coe_eq_pullbackMap (K := K) t
    (U.ι ≫ t) ⟨U.ι, rfl⟩ (Category.comp_id _) ((Category.comp_id _).trans
      (Category.id_comp _).symm))

private theorem onOverlap {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of R)}
    {U : T.Opens} (g : SchemeHomOver (U.ι ≫ t) f)
    (hg : (genericFibreRestrict R K f (U.ι ≫ t) g).val = onOpen uK U)
    (q : SchemeHomOver z (U.ι ≫ t)) :
    (genericFibreRestrict R K f z (schemeHomOverComp q g)).val =
      (genericFibreRestrict R K t z (schemeHomOverComp q ⟨U.ι, rfl⟩)).val ≫ uK.val := by
  rw [genericFibreRestrict_schemeHomOverComp, genericFibreRestrict_schemeHomOverComp,
    schemeHomOverComp_coe, schemeHomOverComp_coe, hg, Category.assoc]

end Glue

theorem exists_opens_extension_of_forall_nhds_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (hloc : ∀ η : T, t.base η = IsLocalRing.closedPoint R →
      (∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) →
      ∃ (U : T.Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ t) f),
        (genericFibreRestrict R K f (U.ι ≫ t) g).val =
          pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t
              (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.val) :
    ∃ (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f),
      (∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) ∧
      (∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
          x.val ∈ V) ∧
      (genericFibreRestrict R K f (V.ι ≫ t) v).val =
        pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.val := by
  classical
  let I := Σ U : T.Opens, {g : SchemeHomOver (U.ι ≫ t) f //
    (genericFibreRestrict R K f (U.ι ≫ t) g).val = onOpen uK U}
  let U : I → T.Opens := fun i => i.1
  let g : ∀ i : I, SchemeHomOver ((U i).ι ≫ t) f := fun i => i.2.val
  let V := ⨆ i, U i
  let cover : V.toScheme.OpenCover := Scheme.Opens.iSupOpenCover U
  let j (i : I) : (U i).toScheme ⟶ V.toScheme := T.homOfLE (le_iSup U i)
  have hj (i : I) : j i ≫ V.ι = (U i).ι := T.homOfLE_ι (le_iSup U i)
  have (i : I) : IsOpenImmersion (j i) := inferInstanceAs
    (IsOpenImmersion (T.homOfLE (le_iSup U i)))
  have agree (i k : I) : pullback.fst (j i) (j k) ≫ (g i).val =
      pullback.snd (j i) (j k) ≫ (g k).val := by
    let z := pullback.fst (j i) (j k) ≫ (U i).ι ≫ t
    have : Smooth z := inferInstance
    have e : pullback.fst (j i) (j k) ≫ (U i).ι = pullback.snd (j i) (j k) ≫ (U k).ι := by
      rw [← hj i, ← hj k, pullback.condition_assoc]
    let a : SchemeHomOver z ((U i).ι ≫ t) := ⟨pullback.fst (j i) (j k), rfl⟩
    let b : SchemeHomOver z ((U k).ι ≫ t) := ⟨pullback.snd (j i) (j k), by
      rw [← Category.assoc, ← e, Category.assoc]⟩
    have eq : schemeHomOverComp a (⟨(U i).ι, rfl⟩ : SchemeHomOver ((U i).ι ≫ t) t) =
        schemeHomOverComp b ⟨(U k).ι, rfl⟩ := Subtype.ext e
    suffices schemeHomOverComp a (g i) = schemeHomOverComp b (g k) from
      congrArg Subtype.val this
    apply genericFibreRestrict_injective_of_flat_of_isSeparated R K f z
    apply Subtype.ext
    rw [onOverlap uK (U := U i) (g i) i.2.property a,
      onOverlap uK (U := U k) (g k) k.2.property b, eq]
  let v := cover.glueMorphisms (fun i => (g i).val) agree
  have hv (i : I) : j i ≫ v = (g i).val := cover.ι_glueMorphisms _ _ i
  have overBase : v ≫ f = V.ι ≫ t := by
    apply cover.hom_ext
    intro i
    change j i ≫ v ≫ f = j i ≫ V.ι ≫ t
    erw [← Category.assoc, hv, (g i).property, ← Category.assoc, hj]
  let p := pullback.fst t (specGenericFibreInclusion R K)
  let A := p.opensRange
  let a : SchemeHomOver (A.ι ≫ t) f :=
    ⟨p.isoOpensRange.inv ≫ uK.val ≫ pullback.fst f (specGenericFibreInclusion R K), by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc uK.val,
        uK.property, ← pullback.condition, Scheme.Hom.isoOpensRange_inv_comp_assoc]⟩
  have ha : (genericFibreRestrict R K f (A.ι ≫ t) a).val = onOpen uK A := by
    have e : pullback.fst (A.ι ≫ t) (specGenericFibreInclusion R K) ≫ p.isoOpensRange.inv =
        (genericFibreRestrict R K t (A.ι ≫ t) ⟨A.ι, rfl⟩).val := by
      rw [← cancel_mono (pullback.fst t (specGenericFibreInclusion R K)),
        genericFibreRestrict_coe_comp_fst, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    unfold onOpen
    rw [← cancel_mono (pullback.fst f (specGenericFibreInclusion R K)),
      genericFibreRestrict_coe_comp_fst, ← e, Category.assoc, Category.assoc]
  let i₀ : I := ⟨A, a, ha⟩
  refine ⟨V, ⟨v, overBase⟩, ?_, ?_, ?_⟩
  · intro x hx
    refine (le_iSup U i₀ : U i₀ ≤ V) ?_
    change x ∈ (pullback.fst t (specGenericFibreInclusion R K)).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst]
    exact (range_specGenericFibreInclusion R K).symm.subset hx
  · let S := {x : T // t.base x = IsLocalRing.closedPoint R}
    have closed : IsClosed {x : T | t.base x = IsLocalRing.closedPoint R} :=
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
        (IsLocalRing.maximalIdeal.isMaximal R)).preimage t.base.hom.continuous
    have : QuasiSober S := closed.isClosedEmbedding_subtypeVal.quasiSober
    intro Z hZ
    let η := genericPoints.ofComponent (⟨Z, hZ⟩ : irreducibleComponents S)
    have maximal : ∀ y : T, y ⤳ η.val.val → t.base y = IsLocalRing.closedPoint R →
        y = η.val.val := by
      intro y hy h
      have ind : Topology.IsInducing (Subtype.val : S → T) := ⟨rfl⟩
      have sp : (⟨y, h⟩ : S) ⤳ η.val := ind.specializes_iff.mp hy
      exact congrArg Subtype.val (TopologicalSpace.forall_specializes_eq_of_mem_genericPoints
        η.property _ sp)
    obtain ⟨B, hb, b, eb⟩ := hloc η.val.val η.val.property maximal
    rw [← onOpen_eq uK B] at eb
    let i : I := ⟨B, b, eb⟩
    exact ⟨η.val, (genericPoints.isGenericPoint_ofComponent (⟨Z, hZ⟩ :
      irreducibleComponents S)).mem, (le_iSup U i : U i ≤ V) hb⟩
  · let q := (genericFibreRestrict R K t (V.ι ≫ t) ⟨V.ι, rfl⟩).val
    have e : (q ≫ p.isoOpensRange.hom) ≫ j i₀ =
        pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K) := by
      rw [← cancel_mono V.ι, Category.assoc, hj, Category.assoc]
      change q ≫ p.isoOpensRange.hom ≫ A.ι = _
      rw [Scheme.Hom.isoOpensRange_hom_ι]
      exact genericFibreRestrict_coe_comp_fst R K t (V.ι ≫ t) ⟨V.ι, rfl⟩
    rw [← onOpen_eq uK V, ← cancel_mono (pullback.fst f (specGenericFibreInclusion R K)),
      genericFibreRestrict_coe_comp_fst, ← e, Category.assoc, hv]
    change (q ≫ p.isoOpensRange.hom) ≫ p.isoOpensRange.inv ≫ uK.val ≫
      pullback.fst f (specGenericFibreInclusion R K) = (q ≫ uK.val) ≫ _
    rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]

theorem exists_opens_extension_of_isProper_of_smooth
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f),
      (∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) ∧
      (∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
          x.val ∈ V) ∧
      (genericFibreRestrict R K f (V.ι ≫ t) v).val =
        pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans
            (Category.id_comp _).symm) ≫ uK.val  := by
  exact exists_opens_extension_of_forall_nhds_extension R K f t uK
    (exists_nhds_extension_of_isProper_of_smooth R K f t uK)

end NeronModelInfra
