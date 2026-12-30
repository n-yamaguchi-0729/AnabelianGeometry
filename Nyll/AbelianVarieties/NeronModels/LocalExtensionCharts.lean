/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.NagataValuativeCriterion.SeparatedAndProper
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.Sober
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.AbelianVarieties.NeronModels.StalkExtensions
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.Gluing.OpenSubschemes
public import Nyll.SchemeTheory.Morphisms.SectionRigidity
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

import Nyll.SchemeTheory.Divisors.ConnectedComplement
import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover

/-! # Spreading a point caught by a model

The source stalk supplies the test valuation. Spread the resulting integral point,
then shrink to an irreducible neighborhood. On its generic fibre it suffices to
compare the two maps at the fraction field of the stalk.
-/

@[expose] public section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace LocalExtensionCharts

theorem isDominant_of_genericPoint_mem {X Y : Scheme.{u}} [IrreducibleSpace Y] (f : X ⟶ Y)
    (h : genericPoint Y ∈ Set.range f.base) : IsDominant f :=
  ⟨fun y => closure_mono (Set.singleton_subset_iff.mpr h)
    (specializes_iff_mem_closure.mp (genericPoint_specializes y))⟩

private theorem stalkDominates {Z : Scheme.{u}} (U : Z.Opens)
    [IrreducibleSpace (U : Scheme.{u})] (x : Z) (hx : x ∈ U) :
    IsDominant (U.fromSpecStalkOfMem x hx) := by
  apply isDominant_of_genericPoint_mem
  let η := genericPoint (U : Scheme.{u})
  have lift : U.ι.base η ∈ Set.range (Z.fromSpecStalk x).base := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_specializes (α := ↥(U : Scheme.{u})) ⟨x, hx⟩).map U.ι.base.hom.continuous
  obtain ⟨q, hq⟩ := lift
  refine ⟨q, U.ι.isOpenEmbedding.injective ?_⟩
  exact (congrArg (fun a : Spec (Z.presheaf.stalk x) ⟶ Z => a.base q)
    (U.fromSpecStalkOfMem_ι x hx)).trans hq

private theorem baseInjects {R A : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra R A] [IsLocalHom (algebraMap R A)] (h : IsIndexOneExtension R A) :
    Function.Injective (algebraMap R (FractionRing A)) := by
  rw [IsScalarTower.algebraMap_eq R A (FractionRing A)]
  suffices hi : Function.Injective (algebraMap R A) from
    (IsFractionRing.injective A (FractionRing A)).comp hi
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  by_contra hk
  have hm := Ring.DimensionLEOne.maximalOfPrime hk (RingHom.ker_isPrime (algebraMap R A))
  apply IsDiscreteValuationRing.not_a_field A
  rw [← h.map_maximalIdeal, Ideal.map_eq_bot_iff_le_ker]
  exact (IsLocalRing.eq_maximalIdeal hm).symm.le

/-- Since the generic base is open, the first projection detects agreement. -/
private theorem restrictPoint {R K A F : Type u} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] [Algebra R A] [Field F] [Algebra A F] [Algebra R F]
    [IsScalarTower R A F] [Algebra K F] [IsScalarTower R K F]
    [IsOpenImmersion (specGenericFibreInclusion R K)]
    {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R A))) f)
    (b : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R A))) g)
    (v : SchemeHomOver f g) (h : a.val ≫ v.val = b.val) :
    (pointGenericFibre (K := K) (K' := F) a).val ≫ (genericFibreRestrict R K g f v).val =
      (pointGenericFibre (K := K) (K' := F) b).val := by
  rw [← cancel_mono (pullback.fst g (specGenericFibreInclusion R K)), Category.assoc,
    genericFibreRestrict_coe_comp_fst, ← Category.assoc, pointGenericFibre_coe_comp_fst,
    pointGenericFibre_coe_comp_fst, Category.assoc, h]

end LocalExtensionCharts

open LocalExtensionCharts

theorem exists_nhds_extension_chart_of_catchesIndexOnePoints
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)} [IsSeparated gK]
    (M : ModelFamily R K gK) (hM : ∀ i, LocallyOfFiniteType (M.str i))
    (hpts : M.CatchesIndexOnePoints)
    {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (ζ : Z) (hζ : z.base ζ = IsLocalRing.closedPoint R)
    (hmax : ∀ y : Z, y ⤳ ζ → z.base y = IsLocalRing.closedPoint R → y = ζ) :
    ∃ (i : M.ι) (U : Z.Opens) (_ : ζ ∈ U) (u : SchemeHomOver (U.ι ≫ z) (M.str i)),
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K (M.str i) (U.ι ≫ z) u)
        (M.chart i)).val =
        pullback.map (U.ι ≫ z) (specGenericFibreInclusion R K) z (specGenericFibreInclusion R K)
          U.ι (𝟙 _)
          (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            uK.val := by
  let : Algebra R (Z.presheaf.stalk ζ) := stalkAlgebra z ζ
  have halg := fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra z ζ
  obtain ⟨hdom, hdvr, hloc, hidx⟩ :=
    NeronModelInfra.isIndexOneExtension_stalk_of_smooth_of_forall_specializes z ζ hζ hmax halg
  have : IsDomain (Z.presheaf.stalk ζ) := hdom
  have : IsDiscreteValuationRing (Z.presheaf.stalk ζ) := hdvr
  have : IsLocalHom (algebraMap R (Z.presheaf.stalk ζ)) := hloc
  let F := FractionRing (Z.presheaf.stalk ζ)
  have inj := baseInjects hidx
  let : Algebra K F := (IsFractionRing.lift inj).toAlgebra
  have : IsScalarTower R K F :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap inj r).symm
  let a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ζ)))) z :=
    ⟨Z.fromSpecStalk ζ, halg⟩
  obtain ⟨i, x, hx⟩ := hpts (Z.presheaf.stalk ζ) F hidx
    (schemeHomOverComp (pointGenericFibre (K := K) (K' := F) a) uK)
  have : LocallyOfFiniteType (M.str i) := hM i
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  obtain ⟨U, hζU, v, hv, hvx⟩ :=
    AlgebraicGeometry.Scheme.exists_opens_extension_of_fromSpecStalk z (M.str i) ζ x.val
      (x.property.trans halg.symm)
  obtain ⟨V, hV, hζV, hirr⟩ := Scheme.exists_isIrreducible_open_of_isDomain_stalk ζ
  let W : Z.Opens := U ⊓ ⟨V, hV⟩
  have hw : ζ ∈ W := ⟨hζU, hζV⟩
  have hW : IsIrreducible (W : Set Z) :=
    ⟨⟨ζ, hw⟩, hirr.isPreirreducible.open_subset W.isOpen fun _ h => h.2⟩
  have : IrreducibleSpace (W : Scheme.{u}) := Subtype.irreducibleSpace hW
  let j : SchemeHomOver (W.ι ≫ z) z := ⟨W.ι, rfl⟩
  let b : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ζ))))
      (W.ι ≫ z) := ⟨W.fromSpecStalkOfMem ζ hw, by
    rw [← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact halg⟩
  let r : (W : Scheme.{u}) ⟶ (U : Scheme.{u}) := Z.homOfLE inf_le_left
  have hr : b.val ≫ r = U.fromSpecStalkOfMem ζ hζU := by
    change W.fromSpecStalkOfMem ζ hw ≫ Z.homOfLE inf_le_left = _
    rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι]
  let w : SchemeHomOver (W.ι ≫ z) (M.str i) := ⟨r ≫ v, by
    rw [Category.assoc, hv, ← Category.assoc]
    exact congrArg (· ≫ z) (Z.homOfLE_ι (show W ≤ U from inf_le_left))⟩
  refine ⟨i, W, hw, w, ?_⟩
  have : IsOpenImmersion (specGenericFibreInclusion R K) := inferInstance
  have : IsReduced Z := isReduced_of_smooth_of_isReduced z
  have : IsReduced (W : Scheme.{u}) := isReduced_of_isOpenImmersion W.ι
  let p := pullback.fst (W.ι ≫ z) (specGenericFibreInclusion R K)
  have : IsReduced (pullback (W.ι ≫ z) (specGenericFibreInclusion R K)) :=
    isReduced_of_isOpenImmersion p
  let t := (pointGenericFibre (K := K) (K' := F) b).val
  have : IsDominant (t ≫ p) := by
    have :=
      Stacks.AlgebraicGeometry.NagataValuativeCriterion.isDominant_specMap_algebraMap_fractionRing
        (Z.presheaf.stalk ζ)
    have := stalkDominates W ζ hw
    rw [show t ≫ p = _ from pointGenericFibre_coe_comp_fst (K := K) (K' := F) b]
    change IsDominant (Spec.map (CommRingCat.ofHom (algebraMap (Z.presheaf.stalk ζ) F)) ≫
      W.fromSpecStalkOfMem ζ hw)
    infer_instance
  have : IsDominant t := IsDominant.of_comp_of_isOpenImmersion t p
  have left := restrictPoint (K := K) (F := F) b x w (by
    change b.val ≫ r ≫ v = x.val
    rw [← Category.assoc, hr, hvx])
  have right := restrictPoint (K := K) (F := F) b a j (W.fromSpecStalkOfMem_ι ζ hw)
  rw [← genericFibreRestrict_coe_eq_pullbackMap (K := K) z (W.ι ≫ z) j (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)]
  apply ext_of_isDominant_of_isSeparated gK ?_ t ?_
  · rw [(schemeHomOverComp (genericFibreRestrict R K (M.str i) (W.ι ≫ z) w) (M.chart i)).property,
      Category.assoc, uK.property, genericFibreRestrict_coe_comp_snd]
  · rw [schemeHomOverComp_coe, ← Category.assoc, left, ← Category.assoc, right]
    exact congrArg Subtype.val hx

end NeronModelInfra
