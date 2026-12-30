/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianBoundaryNormalization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionFieldAutomorphisms
public import Nyll.EtaleFundamentalGroups.Purity.ConnectedCoverGenericNormalizationFinite
public import Nyll.SchemeTheory.Normalization.NormalGenericExtension
public import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
public import Nyll.SchemeTheory.Morphisms.SmoothnessCriteria
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Nyll.SchemeTheory.Morphisms.ProperNormalization
public import Nyll.SchemeTheory.FiniteEtale.Basic
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ProperFlatGeomReduced
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres

/-! # Compactification of a finite étale open cover over a strictly Henselian base -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Kummer

universe u

private theorem smoothOfRelativeDimension_of_dense_open
    {U Y S : Scheme.{u}} (f : Y ⟶ S) [Smooth f]
    (i : U ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (d : ℕ) [SmoothOfRelativeDimension d (i ≫ f)] :
    SmoothOfRelativeDimension d f := by
  classical
  let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension d : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (P := @SmoothOfRelativeDimension d)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
  have hLocal (y : Y) : ∃ (V : Y.Opens), y ∈ V ∧
      SmoothOfRelativeDimension d (V.ι ≫ f) := by
    obtain ⟨V, n, hy, hn⟩ := Smooth.exists_mem_and_smoothOfRelativeDimension_opensInclusion_comp f y
    let : SmoothOfRelativeDimension n (V.ι ≫ f) := hn
    obtain ⟨_, hv, w, rfl⟩ := hi.inter_open_nonempty V V.is_open' ⟨y, hy⟩
    let p := pullback.fst V.ι i
    let q := pullback.snd V.ι i
    let g := p ≫ V.ι ≫ f
    let : IsOpenImmersion p := inferInstanceAs (IsOpenImmersion (pullback.fst V.ι i))
    let : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion (pullback.snd V.ι i))
    let : SmoothOfRelativeDimension n g := by
      have hd : SmoothOfRelativeDimension (0 + n) (p ≫ V.ι ≫ f) := inferInstance
      exact Nat.zero_add n ▸ hd
    let : SmoothOfRelativeDimension d g := by
      change SmoothOfRelativeDimension d (p ≫ V.ι ≫ f)
      rw [pullback.condition_assoc]
      have hd : SmoothOfRelativeDimension (0 + d) (q ≫ i ≫ f) := inferInstance
      exact Nat.zero_add d ▸ hd
    obtain ⟨z, _⟩ := mem_range_snd_of_isPullback (IsPullback.of_hasPullback V.ι i)
      (show i w ∈ Set.range V.ι from ⟨⟨i w, hv⟩, rfl⟩)
    obtain ⟨A, hA, E, hE, hz, le, hs⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := g) z
    obtain ⟨A', hA', E', hE', hz', le', hs'⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := g) z
    have he : n = d :=
      SmoothDimensionCharts.eq_of_isStandardSmoothOfRelativeDimension_appLE g z
        ⟨A, hA⟩ ⟨E, hE⟩ hz le hs ⟨A', hA'⟩ ⟨E', hE'⟩ hz' le' hs'
    exact ⟨V, hy, he ▸ hn⟩
  choose V hy hV using hLocal
  let 𝒰 : Y.OpenCover :=
    { I₀ := Y
      X := fun y => V y
      f := fun y => (V y).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun y => ⟨y, ⟨⟨y, hy y⟩, rfl⟩⟩, fun _ => inferInstance⟩ }
  exact IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension d) 𝒰 hV

/-- A smooth proper integral scheme over a strictly Henselian local ring has connected fibres. -/
theorem geometricallyConnected_of_strictHenselian_smoothProper
    {B : CommRingCat.{u}} [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec B) [Smooth f] [IsProper f] :
    GeometricallyConnected f := by
  let : GeometricallyReduced f := by
    constructor
    intro K _ y Z v w hs
    let : Smooth w := MorphismProperty.of_isPullback (P := @Smooth) hs inferInstance
    let : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := fun z => by
      let : IsDomain (Z.presheaf.stalk z) :=
        (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field w z).1
      infer_instance
    exact isReduced_of_isReduced_stalk Z
  let d := f.fromNormalization
  let : IsFiniteEtale d :=
    IsFiniteEtale.of_stacks
      (Stacks.SteinFactorization.isFinite_and_etale_fromNormalization_of_properFlat f
        ⟨inferInstance, inferInstance, inferInstance⟩)
  let z := f.toNormalization (Classical.choice (inferInstance : Nonempty Y))
  obtain ⟨v, hOpen, hsec, _⟩ := exists_openSection_of_finiteEtale_strictHenselian d z
  let : IsOpenImmersion v := hOpen
  let : IsClosedImmersion (v ≫ d) := hsec ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Spec B)))
  let : IsClosedImmersion v := IsClosedImmersion.of_comp v d
  have hDense : DenseRange v :=
    v.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace v
  have hSurj : Function.Surjective v := Set.range_eq_univ.mp
    (v.isClosedEmbedding.isClosed_range.closure_eq.symm.trans hDense.closure_eq)
  let : Epi v.base := (TopCat.epi_iff_surjective _).mpr hSurj
  let : IsIso v := (isIso_iff_isOpenImmersion_and_epi_base v).mpr ⟨hOpen, inferInstance⟩
  let : IsIso (v ≫ d) := hsec ▸ inferInstanceAs (IsIso (𝟙 (Spec B)))
  let : IsIso d := IsIso.of_isIso_comp_left (f := v) d
  let hConn :=
    Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper f
  rw [← f.toNormalization_fromNormalization]
  constructor
  intro K _ y Z a b hs
  apply hConn.geometrically_connectedSpace (y ≫ inv d) a b
  exact hs.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso d).symm
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Scheme.Hom.toNormalization_fromNormalization, Iso.symm_hom, asIso_inv,
        Iso.refl_hom, Category.id_comp, IsIso.comp_inv_eq, d])
    (by simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.id_comp])

/-- The normalization of the original curve in the function field of an
invertible-degree finite étale Galois cover of its marked open is a smooth
proper curve with geometrically connected fibres. The cover identifies
with the open complement of the finite étale reduced boundary. -/
theorem exists_smoothProper_compactification_of_galois_openCover
    (B : CommRingCat.{u}) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec B) [SmoothOfRelativeDimension 1 f] [IsProper f]
    (I : X.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ f)]
    (O : X.Opens) [Nonempty O] (hO : (O : Set X) = (I.support : Set X)ᶜ)
    (W : FiniteEtale (O : Scheme)) [PreGaloisCategory.IsGalois W]
    (hUnit : IsUnit ((Nat.card (Aut W) : ℕ) : B)) :
    ∃ (Y : Scheme.{u}) (n : Y ⟶ X) (i : W.left ⟶ Y) (_ : IsIntegral Y),
      IsNormalIntegral Y ∧ IsFinite n ∧ IsPullback i W.hom n O.ι ∧ IsOpenImmersion i ∧
        Set.range i = ((I.comap n).radical.support : Set Y)ᶜ ∧
        SmoothOfRelativeDimension 1 (n ≫ f) ∧ IsProper (n ≫ f) ∧
        GeometricallyConnected (n ≫ f) ∧
        IsFiniteEtale ((I.comap n).radical.subschemeι ≫ n ≫ f) := by
  let U : Scheme := O
  let j : U ⟶ X := O.ι
  let : IsIntegral U := isIntegral_of_isOpenImmersion j
  let : IsNormalIntegral U := IsNormalIntegral.of_isOpenImmersion j
  let : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let L := W.left.functionField
  let : Algebra U.functionField L := finiteEtaleFunctionFieldAlgebra W
  let e := j.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra X.functionField L :=
    ((algebraMap U.functionField L).comp e.toRingHom).toAlgebra
  have hcompat :
      (algebraMap X.functionField L).comp e.symm.toRingHom =
        (RingEquiv.refl L).toRingHom.comp (algebraMap U.functionField L) := by
    ext a
    exact congrArg (algebraMap U.functionField L) (e.apply_symm_apply a)
  let : FiniteDimensional U.functionField L :=
    finiteDimensional_functionField_of_finiteEtale_isConnected W
  let : FiniteDimensional X.functionField L :=
    Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) hcompat
  let : _root_.IsGalois U.functionField L :=
    isGalois_functionField_of_isGalois_finiteEtale W inferInstance
  let : _root_.IsGalois X.functionField L :=
    _root_.IsGalois.of_equiv_equiv (f := e.symm) (g := RingEquiv.refl L) hcompat
  have hdegree : Module.finrank X.functionField L = Nat.card (Aut W) :=
    (Algebra.finrank_eq_of_equiv_equiv e.symm (RingEquiv.refl L) hcompat).symm.trans
      (natCard_finiteEtaleAut_eq_finrank_functionField_of_isGalois W inferInstance).symm
  let g := X.genericExtensionMorphism L
  let k := FiniteEtale.connectedCoverGenericComposite W ≫ j
  have hsource : g = k :=
    FiniteEtale.genericExtensionMorphism_eq_connectedCoverGenericComposite_comp j W
  let E := Scheme.Hom.normalizationSourceIso g k (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.id_comp] using hsource.symm)
  let F := FiniteEtale.connectedCoverGenericNormalizationPullbackIso W j
  let i' := F.hom ≫ pullback.fst k.fromNormalization j
  have hF := FiniteEtale.connectedCoverGenericNormalizationPullbackIso_hom_snd W j
  have hk : IsPullback i' W.hom k.fromNormalization j := by
    apply IsPullback.of_iso_pullback _ F rfl hF
    exact ⟨by rw [← hF, Category.assoc, Category.assoc, pullback.condition]⟩
  have hE : E.hom ≫ k.fromNormalization = g.fromNormalization :=
    Scheme.Hom.normalizationSourceIso_hom_fromNormalization g k _ _
  have hE' : E.inv ≫ g.fromNormalization = k.fromNormalization := by
    rw [← hE, Iso.inv_hom_id_assoc]
  let n := g.fromNormalization
  let i := i' ≫ E.inv
  have hp : IsPullback i W.hom n j :=
    hk.of_iso (Iso.refl _) E.symm (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp, i])
      (by simp only [Functor.const_obj_obj, Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, n] using hE'.symm)
      (by simp only [Functor.const_obj_obj, Iso.refl_hom, Category.comp_id, Category.id_comp])
  have hEt : Etale (pullback.fst j n) := by
    let E' := hp.flip.isoPullback
    let : Etale W.hom := W.prop.toEtale
    have hFst : E'.hom ≫ pullback.fst j n = W.hom := hp.flip.isoPullback_hom_fst
    have h := congrArg (fun k : W.left ⟶ U => E'.inv ≫ k) hFst
    rw [Iso.inv_hom_id_assoc] at h
    rw [h]
    infer_instance
  have hOpen : IsOpenImmersion i :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp.flip inferInstance
  have hRange : Set.range i = ((I.comap n).radical.support : Set g.normalization)ᶜ := by
    ext y
    rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap]
    change y ∈ Set.range i ↔ n y ∈ (I.support : Set X)ᶜ
    rw [← hO]
    constructor
    · rintro ⟨z, rfl⟩
      have hz : n (i z) = j (W.hom z) :=
        congrArg (fun a : W.left ⟶ X => a z) hp.w
      exact hz.symm ▸ (W.hom z).property
    · intro hy
      exact mem_range_snd_of_isPullback hp.flip ⟨⟨n y, hy⟩, rfl⟩
  obtain ⟨hSmooth, hProper, hBoundary⟩ :=
    smooth_proper_and_finiteEtale_normalization_of_finiteEtale_boundary B X L f I O hO
      (hdegree.symm ▸ hUnit) hEt
  let : Smooth (n ≫ f) := hSmooth
  let : IsProper (n ≫ f) := hProper
  let : IsOpenImmersion i := hOpen
  let : IsFiniteEtale W.hom := W.prop
  let : SmoothOfRelativeDimension 1 (i ≫ n ≫ f) := by
    rw [hp.w_assoc f]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + (0 + 1)) (W.hom ≫ j ≫ f))
  have hDense : DenseRange i := i.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace i
  exact ⟨g.normalization, n, i, inferInstance,
    genericExtensionNormalization_isNormalIntegral X L,
    Scheme.Hom.isFinite_fromNormalization_genericExtension X L, hp, hOpen, hRange,
    smoothOfRelativeDimension_of_dense_open (n ≫ f) i hDense 1, hProper,
    geometricallyConnected_of_strictHenselian_smoothProper (n ≫ f), hBoundary⟩

end EtaleFundamentalGroups.Kummer
