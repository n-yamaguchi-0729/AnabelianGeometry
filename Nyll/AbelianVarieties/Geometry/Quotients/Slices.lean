/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
import Mathlib.AlgebraicGeometry.AffineSpace

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Nyll.AbelianVarieties.Geometry.Quotients.Neighborhoods
public import Nyll.AbelianVarieties.Geometry.Quotients.Action
public import Nyll.SchemeTheory.Etale.Neighborhoods
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SmoothClosedImmersionCoordinates
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.AtPointCriteria
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.BaseChangeLocus
import StacksFrontier.AlgebraicGeometry.Variety.MiracleFlatEtale

/-!
# Affine étale slices for relative group actions

An étale chart adapted to a smooth closed immersion supplies horizontal
coordinates. Their fibre through the identity meets the subgroup étale-locally
in dimension zero. Inversion identifies this intersection with the action
fibre, so the unramified base change criterion applies directly.
-/

@[expose] public section

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.FiniteSliceLocus
open AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus
open Stacks.AlgebraicGeometry

universe u

section Fibre

variable {k : Type u} [Field k] {G N S : Scheme.{u}} {f : G ⟶ Spec (.of k)}
    (L : RelativeGroupLaw k f) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f))
    (hi : LN.IsHom L ⟨i, rfl⟩) (j : S ⟶ G)

private theorem unitAt {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) :
    t ≫ (L.one (𝟙 _)).val = (L.one t).val :=
  congrArg Subtype.val (L.one_natural _ t t (Category.comp_id _))

include hi in
/-- The action fibre at the unit is the intersection with the subgroup.
Its two descriptions differ by inversion of the subgroup coordinate. -/
private theorem unitFibre [IsClosedImmersion i] [Etale (pullback.snd i j ≫ j ≫ f)] :
    Etale (pullback.snd (amap L i j) (L.one (𝟙 _)).val) := by
  let e := (L.one (𝟙 _)).val
  let a := amap L i j
  let x := pullback.fst (i ≫ f) (j ≫ f)
  let y := pullback.snd (i ≫ f) (j ≫ f)
  let p := pullback.fst a e
  let q := pullback.snd a e
  let u := pullback.fst i j
  let v := pullback.snd i j
  have ep : e ≫ f = 𝟙 _ := (L.one _).property
  have base : p ≫ x ≫ i ≫ f = q := by
    rw [← amap_over' L i j, ← Category.assoc, pullback.condition, Category.assoc, ep,
      Category.comp_id]
  have target : (p ≫ y) ≫ j ≫ f = q := by rw [Category.assoc, ← pullback.condition]; exact base
  let n : SchemeHomOver q (i ≫ f) := ⟨p ≫ x, (Category.assoc _ _ _).trans base⟩
  let z : SchemeHomOver q f := ⟨(p ≫ y) ≫ j, (Category.assoc _ _ _).trans target⟩
  have product : L.mul q (ipt i n) z = L.one q := by
    apply Subtype.ext
    have act := comp_amap L i j p q base
    rw [← unitAt L q, ← pullback.condition (f := a) (g := e), act]
    exact L.mul_val_congr rfl (Category.assoc p y j)
  have inverse : (LN.inv q n).val ≫ i = (p ≫ y) ≫ j := by
    change (ipt i (LN.inv q n)).val = z.val
    rw [ipt_inv L i LN hi]
    exact congrArg Subtype.val (show L.inv q (ipt i n) = z by
      rw [← L.one_mul q z, ← L.inv_mul_cancel q (ipt i n), L.mul_assoc, product, L.mul_one])
  let b := pullback.lift _ _ inverse
  have bv : b ≫ v = p ≫ y := pullback.lift_snd _ _ _
  let t := v ≫ j ≫ f
  let r : SchemeHomOver t (i ≫ f) :=
    ⟨u, by rw [← Category.assoc, pullback.condition, Category.assoc]⟩
  let c := pairNS i j (LN.inv t r) v rfl
  have cy : c ≫ y = v := pairNS_snd i j _ _ _
  have ca : c ≫ a = t ≫ e := by
    have eq : (⟨v ≫ j, Category.assoc _ _ _⟩ : SchemeHomOver t f) = ipt i r :=
      Subtype.ext pullback.condition.symm
    rw [pairNS_amap, eq, ipt_inv L i LN hi, L.inv_mul_cancel, unitAt]
  let d := pullback.lift _ _ ca
  have dp : d ≫ p = c := pullback.lift_fst _ _ _
  have dq : d ≫ q = t := pullback.lift_snd _ _ _
  have bt : b ≫ t = q := by
    change b ≫ v ≫ j ≫ f = _
    rw [← Category.assoc, bv, target]
  have db : d ≫ b = 𝟙 _ := by
    apply (cancel_mono v).mp
    rw [Category.assoc, bv, ← Category.assoc, dp, cy, Category.id_comp]
  have bd : b ≫ d = 𝟙 _ := by
    obtain ⟨_, _, unique, _⟩ := L.action_shear_and_equivalence_of_isClosedImmersion i LN hi
    have same : b ≫ c ≫ FiniteLocus.productMap i j = p ≫ FiniteLocus.productMap i j := by
      apply unique
      · simp only [Category.assoc, FiniteLocus.productMap, pullback.lift_snd]
        rw [← Category.assoc c, cy, ← Category.assoc b, bv, Category.assoc]
      · rw [Category.assoc, Category.assoc c, Category.assoc p, ca, ← Category.assoc, bt,
          pullback.condition]
    apply pullback.hom_ext
    · rw [Category.assoc, dp, Category.id_comp]
      apply pullback.hom_ext
      · have fst : FiniteLocus.productMap i j ≫ pullback.fst (i ≫ f) f = x :=
          (pullback.lift_fst _ _ _).trans (Category.comp_id _)
        change (b ≫ c) ≫ x = p ≫ x
        rw [← fst, ← Category.assoc, Category.assoc b c, same, Category.assoc]
      · rw [Category.assoc, cy, bv]
    · rw [Category.assoc, dq, bt, Category.id_comp]
  have : IsIso b := ⟨⟨d, bd, db⟩⟩
  change Etale q
  rw [← bt]
  infer_instance

include hi in
private theorem unramifiedAtUnit [IsClosedImmersion i] [Smooth (i ≫ f)] [Smooth (j ≫ f)]
    [Etale (pullback.snd i j ≫ j ≫ f)] (w : Spec (.of k) ⟶ S)
    (hw : w ≫ j ≫ f = 𝟙 _) (he : w ≫ j = (L.one (𝟙 _)).val) :
    ((amap L i j).stalkMap
      (pairNS i j (LN.one (𝟙 _)) w hw (IsLocalRing.closedPoint k))).hom.FormallyUnramified := by
  let z := pairNS i j (LN.one (𝟙 _)) w hw
  let e := (L.one (𝟙 _)).val
  let a := amap L i j
  have ze : z ≫ a = e := by
    have eq : ipt i (LN.one (𝟙 _)) = L.one (𝟙 _) := hi.one _
    rw [pairNS_amap, eq, L.one_mul]
    exact he
  have : LocallyOfFiniteType (a ≫ f) := by rw [amap_over]; infer_instance
  have : LocallyOfFiniteType a := locallyOfFiniteType_of_comp a f
  let v := pullback.lift z (𝟙 _) (ze.trans (Category.id_comp e).symm)
  let x := v (IsLocalRing.closedPoint k)
  have hx : pullback.fst a e x = z (IsLocalRing.closedPoint k) :=
    congrArg (fun b : Spec (.of k) ⟶ pullback (i ≫ f) (j ≫ f) => b (IsLocalRing.closedPoint k))
      (show v ≫ pullback.fst a e = z from pullback.lift_fst _ _ _)
  have : Etale (pullback.snd a e) := unitFibre L i LN hi j
  change (a.stalkMap (z (IsLocalRing.closedPoint k))).hom.FormallyUnramified
  rw [← hx, ← unramifiedAt_iff_formallyUnramified_stalkMap,
    unramifiedAt_iff_of_isPullback (IsPullback.of_hasPullback a e) x,
    unramifiedAt_iff_formallyUnramified_stalkMap]
  exact FormallyUnramified.stalkMap _ _

end Fibre

section Coordinates

variable (B : Scheme.{u}) (m n : ℕ)

private noncomputable abbrev space (d : ℕ) := AffineSpace (ULift.{u} (Fin d)) B
private noncomputable abbrev projection (d : ℕ) := (AffineSpace.over (ULift.{u} (Fin d)) B).hom

private noncomputable abbrev horizontal : space B (m + n) ⟶ space B m :=
  AffineSpace.reindex (fun i : ULift (Fin m) => ULift.up (Fin.castAdd n i.down)) B

private noncomputable abbrev vertical : space B (m + n) ⟶ space B n :=
  AffineSpace.reindex (fun i : ULift (Fin n) => ULift.up (Fin.natAdd m i.down)) B

private theorem firstOver :
    horizontal B m n ≫ projection B m = projection B (m + n) := AffineSpace.reindex_over _ _

private theorem firstSection : coordinateSubspaceEmbedding B m n ≫ horizontal B m n = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · change _ ≫ projection B m = _ ≫ projection B m
    rw [Category.assoc, firstOver, Category.id_comp]
    exact AffineSpace.homOfVector_over _ _
  · rintro ⟨i⟩
    simp only [horizontal, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.reindex_appTop_coord, coordinateSubspaceEmbedding_firstCoordinate,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem coordinateProduct :
    IsPullback (horizontal B m n) (vertical B m n) (projection B m) (projection B n) := by
  let p := pullback.fst (projection B m) (projection B n)
  let q := pullback.snd (projection B m) (projection B n)
  have l : vertical B m n ≫ projection B n = projection B (m + n) := AffineSpace.reindex_over _ _
  have comm := (firstOver B m n).trans l.symm
  let r := pullback.lift _ _ comm
  let s := AffineSpace.homOfVector (p ≫ projection B m) (fun i : ULift.{u} (Fin (m + n)) =>
    Fin.addCases (fun a => p.appTop (AffineSpace.coord B (ULift.up a)))
      (fun b => q.appTop (AffineSpace.coord B (ULift.up b))) i.down)
  have hs : s ≫ projection B (m + n) = p ≫ projection B m := AffineSpace.homOfVector_over _ _
  have sp : s ≫ horizontal B m n = p := by
    apply AffineSpace.hom_ext
    · change _ ≫ projection B m = _ ≫ projection B m
      rw [Category.assoc, firstOver, hs]
    · rintro ⟨i⟩
      simp only [s, horizontal, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.reindex_appTop_coord, AffineSpace.homOfVector_appTop_coord, Fin.addCases_left]
  have sq : s ≫ vertical B m n = q := by
    apply AffineSpace.hom_ext
    · change _ ≫ projection B n = _ ≫ projection B n
      rw [Category.assoc, l, hs, pullback.condition]
    · rintro ⟨i⟩
      simp only [s, vertical, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.reindex_appTop_coord, AffineSpace.homOfVector_appTop_coord, Fin.addCases_right]
  have rp : r ≫ p = horizontal B m n := pullback.lift_fst _ _ _
  have rq : r ≫ q = vertical B m n := pullback.lift_snd _ _ _
  have rs : r ≫ s = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · change _ ≫ projection B (m + n) = _ ≫ projection B (m + n)
      rw [Category.assoc, hs, ← Category.assoc, rp, firstOver, Category.id_comp]
    · rintro ⟨i⟩
      induction i using Fin.addCases with
      | left a =>
        have h : r ≫ s ≫ horizontal B m n = horizontal B m n := by rw [sp, rp]
        simpa only [horizontal, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          AffineSpace.reindex_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply] using
          congrArg (fun b => b.appTop (AffineSpace.coord B (ULift.up a))) h
      | right a =>
        have h : r ≫ s ≫ vertical B m n = vertical B m n := by rw [sq, rq]
        simpa only [vertical, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          AffineSpace.reindex_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply] using
          congrArg (fun b => b.appTop (AffineSpace.coord B (ULift.up a))) h
  have sr : s ≫ r = 𝟙 _ :=
    pullback.hom_ext (by rw [Category.assoc, rp, sp, Category.id_comp])
      (by rw [Category.assoc, rq, sq, Category.id_comp])
  exact IsPullback.of_iso_pullback ⟨comm⟩ ⟨r, s, rs, sr⟩ rp rq

end Coordinates

private theorem liftFieldPoint {k : Type u} [Field k] {X : Scheme.{u}} (U : X.Opens)
    (x : Spec (.of k) ⟶ X) (mem : x (IsLocalRing.closedPoint k) ∈ U) :
    ∃ y : Spec (.of k) ⟶ U.toScheme, y ≫ U.ι = x := by
  have h : Set.range x.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint k)]
    exact mem
  exact ⟨IsOpenImmersion.lift U.ι x h, IsOpenImmersion.lift_fac _ _ _⟩

/-- Take the fibre of the horizontal coordinates through the marked
point. Its intersection with the closed subscheme is étale over the field. -/
private theorem transverseChart {k : Type u} [Field k] {G N : Scheme.{u}}
    (f : G ⟶ Spec (.of k)) (i : N ⟶ G) [IsClosedImmersion i]
    (g h : ℕ) [SmoothOfRelativeDimension g f] [SmoothOfRelativeDimension h (i ≫ f)]
    (y : Spec (.of k) ⟶ N) (hy : y ≫ i ≫ f = 𝟙 _) :
    h ≤ g ∧ ∃ (S : Scheme.{u}) (j : S ⟶ G) (z : Spec (.of k) ⟶ S),
      z ≫ j = y ≫ i ∧ IsAffine S ∧ SmoothOfRelativeDimension (g - h) (j ≫ f) ∧
        Etale (pullback.snd i j ≫ j ≫ f) := by
  let B := Spec (.of k)
  let o := IsLocalRing.closedPoint k
  have : Smooth f := SmoothOfRelativeDimension.smooth g _
  have : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h _
  obtain ⟨m, n, U, mem, π, q, et, base, square⟩ :=
    exists_etale_coordinateSubspaceEmbedding_isPullback f i (y o)
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at square
  let V := i ⁻¹ᵁ U
  let d := i ∣_ U
  have : Etale q := MorphismProperty.of_isPullback (P := @Etale) square et
  let r := π ≫ horizontal B m n
  have dr : d ≫ r = q := by
    unfold r
    rw [← Category.assoc, square.w, Category.assoc, firstSection, Category.comp_id]
  have rb : r ≫ projection B m = U.ι ≫ f := by rw [Category.assoc, firstOver, base]
  have qb : q ≫ projection B m = V.ι ≫ i ≫ f := by
    rw [← dr, Category.assoc, rb, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  have dims (a : ℕ) : SmoothOfRelativeDimension a (projection B a) :=
    AffineSpace.smoothOfRelativeDimension_fin a
  have dimG : m + n = g := by
    have : SmoothOfRelativeDimension (m + n) (U.ι ≫ f) := by
      rw [← base]
      have := dims (m + n)
      exact SmoothOfRelativeDimension.etale_comp _ _ _
    have : SmoothOfRelativeDimension g (U.ι ≫ f) := SmoothOfRelativeDimension.etale_comp _ _ _
    exact SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension (U.ι ≫ f) ⟨i (y o), mem⟩
  have dimN : m = h := by
    have : SmoothOfRelativeDimension m (V.ι ≫ i ≫ f) := by
      rw [← qb]
      have := dims m
      exact SmoothOfRelativeDimension.etale_comp _ _ _
    have : SmoothOfRelativeDimension h (V.ι ≫ i ≫ f) := SmoothOfRelativeDimension.etale_comp _ _ _
    exact SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension (V.ι ≫ i ≫ f) ⟨y o, mem⟩
  have : MorphismProperty.IsStableUnderBaseChange
      (@SmoothOfRelativeDimension n : MorphismProperty Scheme.{u}) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  have : SmoothOfRelativeDimension n (horizontal B m n) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
      (coordinateProduct B m n).flip (dims n)
  have : SmoothOfRelativeDimension n r :=
    SmoothOfRelativeDimension.etale_comp n π (horizontal B m n)
  obtain ⟨y', hy'⟩ := liftFieldPoint V y mem
  let x := y' ≫ q
  have xb : x ≫ projection B m = 𝟙 _ := by
    rw [Category.assoc, qb, ← Category.assoc, hy', hy]
  let S := pullback r x
  let a := pullback.fst r x
  let b := pullback.snd r x
  let j := a ≫ U.ι
  have jf : j ≫ f = b := by
    rw [Category.assoc, ← rb, ← Category.assoc, pullback.condition, Category.assoc,
      xb, Category.comp_id]
  have : SmoothOfRelativeDimension n b := MorphismProperty.of_isPullback
    (P := @SmoothOfRelativeDimension n) (IsPullback.of_hasPullback r x) inferInstance
  let z := pullback.lift (y' ≫ d) (𝟙 B) (show (y' ≫ d) ≫ r = 𝟙 B ≫ x by
    rw [Category.assoc, dr, Category.id_comp])
  have zj : z ≫ j = y ≫ i := by
    change z ≫ a ≫ U.ι = _
    rw [pullback.lift_fst_assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc, hy']
  let c := pullback.snd d a
  have sq : IsPullback (pullback.fst d a) (c ≫ b) q x := by
    rw [← dr]
    exact ((IsPullback.of_hasPullback d a).flip.paste_horiz
      (IsPullback.of_hasPullback r x).flip).flip
  have : Etale (c ≫ b) := MorphismProperty.of_isPullback (P := @Etale) sq inferInstance
  have ambient : IsPullback (pullback.fst d a ≫ V.ι) c i j :=
    (IsPullback.of_hasPullback d a).paste_horiz (isPullback_morphismRestrict i U).flip
  obtain ⟨_, ⟨W, affine, rfl⟩, hz, _⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (z o)) isOpen_univ
  change S.Opens at W
  obtain ⟨w, hw⟩ := liftFieldPoint W z hz
  refine ⟨by omega, W.toScheme, W.ι ≫ j, w, ?_, affine, ?_, ?_⟩
  · rw [← Category.assoc, hw, zj]
  · rw [Category.assoc, jf, show g - h = n by omega]
    exact SmoothOfRelativeDimension.etale_comp _ _ _
  · have small := (IsPullback.of_hasPullback c W.ι).paste_horiz ambient
    rw [← small.isoPullback_inv_snd, Category.assoc, Category.assoc W.ι, jf,
      ← Category.assoc (pullback.snd c W.ι), ← pullback.condition, Category.assoc]
    infer_instance

theorem exists_affine_formallyUnramified_stalkMap_action_one
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) (L :
      RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    h ≤ g ∧ ∃ (S' : Scheme.{u}) (j' : S' ⟶ G) (eS : Spec (CommRingCat.of k) ⟶ S')
      (heS : eS ≫ j' ≫ f = 𝟙 _),
      IsAffine S' ∧ SmoothOfRelativeDimension (g - h) (j' ≫ f) ∧
      ((pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action
            i).stalkMap
        (pullback.lift (LN.one (𝟙 _)).val eS ((LN.one (𝟙 _)).property.trans heS.symm)
          (IsLocalRing.closedPoint k))).hom.FormallyUnramified := by
  obtain ⟨le, S, j, z, zj, aff, dim, intersection⟩ :=
    transverseChart f i g h (LN.one (𝟙 _)).val (LN.one (𝟙 _)).property
  have incl : LN.IsHom L ⟨i, rfl⟩ := hi
  have he : z ≫ j = (L.one (𝟙 _)).val := zj.trans (congrArg Subtype.val (incl.one _))
  have hz : z ≫ j ≫ f = 𝟙 _ := by rw [← Category.assoc, he]; exact (L.one _).property
  have : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth (g - h) _
  have : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h _
  exact ⟨le, S, j, z, hz, aff, dim, unramifiedAtUnit L i LN incl j z hz he⟩

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.FiniteSliceLocus
open AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus

universe u

/-- Restricting the slice to an open is the same as restricting its action
to the inverse image of that open under the second projection. -/
private theorem restrictEtaleSlice {k : Type u} [Field k] {G N S : Scheme.{u}}
    {f : G ⟶ Spec (.of k)} (L : RelativeGroupLaw k f) (i : N ⟶ G) (j : S ⟶ G)
    (V : S.Opens) (et : Etale ((pullback.snd (i ≫ f) (j ≫ f) ⁻¹ᵁ V).ι ≫ amap L i j)) :
    Etale (amap L i (V.ι ≫ j)) := by
  let p := pullback.fst (i ≫ f) (j ≫ f)
  let q := pullback.snd (i ≫ f) (j ≫ f)
  let a := (q ⁻¹ᵁ V).ι
  have h : IsPullback (a ≫ p) (q ∣_ V) (i ≫ f) ((V.ι ≫ j) ≫ f) := by
    rw [Category.assoc V.ι]
    exact ((isPullback_morphismRestrict q V).paste_vert
      (IsPullback.of_hasPullback (i ≫ f) (j ≫ f)).flip).flip
  have mapEq : FiniteLocus.productMap i (V.ι ≫ j) =
      h.isoPullback.inv ≫ a ≫ FiniteLocus.productMap i j := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc h.isoPullback.inv, Category.assoc a,
        pullback.lift_fst,
        Category.comp_id, Category.comp_id]
      exact h.isoPullback_inv_fst.symm
    · rw [pullback.lift_snd, Category.assoc h.isoPullback.inv, Category.assoc a,
        pullback.lift_snd]
      change _ = h.isoPullback.inv ≫ a ≫ q ≫ j
      rw [← Category.assoc a, ← morphismRestrict_ι, ← Category.assoc h.isoPullback.inv,
        ← Category.assoc h.isoPullback.inv, h.isoPullback_inv_snd]
      exact (Category.assoc _ _ _).symm
  unfold amap
  rw [mapEq, Category.assoc h.isoPullback.inv, Category.assoc a]
  exact inferInstanceAs (Etale (h.isoPullback.inv ≫ (a ≫ amap L i j)))

theorem exists_affine_etale_slice_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    ∃ (S : Scheme.{u}) (j : S ⟶ G), IsAffine S ∧ Nonempty S ∧ SmoothOfRelativeDimension (g - h) (j
      ≫ f) ∧
      Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action
            i) := by
  obtain ⟨le, X, j, x, overPoint, _, dim, unr⟩ :=
    exists_affine_formallyUnramified_stalkMap_action_one k f L g i LN h hi
  let p := pullback.snd (i ≫ f) (j ≫ f)
  have : MorphismProperty.IsStableUnderBaseChange
      (@SmoothOfRelativeDimension h : MorphismProperty Scheme.{u}) :=
    smoothOfRelativeDimension_isStableUnderBaseChange h
  have : SmoothOfRelativeDimension h p := MorphismProperty.of_isPullback
    (P := @SmoothOfRelativeDimension h) (IsPullback.of_hasPullback (i ≫ f) (j ≫ f)) inferInstance
  have : SmoothOfRelativeDimension g (p ≫ j ≫ f) := by
    simpa only [Nat.add_sub_cancel' le] using
      (inferInstance : SmoothOfRelativeDimension (h + (g - h)) (p ≫ j ≫ f))
  obtain ⟨W, mem, et⟩ :=
    exists_etale_opensInclusion_comp_of_formallyUnramified_stalkMap_of_smoothOfRelativeDimension
      g (p ≫ j ≫ f) f (amap L i j) (amap_over L i j) _ unr
  have : Smooth f := SmoothOfRelativeDimension.smooth g _
  have : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth (g - h) _
  obtain ⟨U, hx, chart⟩ :=
    exists_opens_etale_preimage_snd_action_of_etale_nhds k f L i LN hi X j x overPoint W mem et
  obtain ⟨_, ⟨V, affine, rfl⟩, point, sub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  change X.Opens at V
  refine ⟨V.toScheme, V.ι ≫ j, affine, ⟨⟨_, point⟩⟩, ?_, restrictEtaleSlice L i j V ?_⟩
  · simpa only [Category.assoc, Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + (g - h)) (V.ι ≫ j ≫ f))
  · have smaller : p ⁻¹ᵁ V ≤ p ⁻¹ᵁ U := fun _ h => sub h
    rw [← Scheme.homOfLE_ι _ smaller, Category.assoc]
    infer_instance

end GoodReductionJacobian.RelativeGroupLaw
end
