/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Tactic.Set
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Finite
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFinite
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
public import Nyll.AbelianVarieties.Geometry.Quotients.Action
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.Affine.OpenNeighborhoods
public import Nyll.SchemeTheory.Descent.FiniteQuotients
public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Action
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Finite slices for a smooth subgroup action

The maximal finite locus of a transverse slice is stable under translations.
Its pullback relation is finite, flat, and locally of finite presentation on a nonempty slice.
-/

@[expose] public section

section
namespace AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

variable {k : Type u} [Field k] {G N S : Scheme.{u}} {f : G ⟶ Spec (.of k)}
  (L : RelativeGroupLaw k f) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (j : S ⟶ G)

/-- Evaluate a section as a constant point of an arbitrary test scheme. -/
def constant {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (a : SchemeHomOver (𝟙 (Spec (.of k))) f) :=
  GoodReductionJacobian.schemeHomOverComp t (Category.comp_id _) a

/-- Left translation by a rational point. -/
def trans (a : SchemeHomOver (𝟙 (Spec (.of k))) f) : G ⟶ G :=
  (L.mul f (constant f a) ⟨𝟙 G, Category.id_comp _⟩).val

theorem trans_over (a : SchemeHomOver (𝟙 (Spec (.of k))) f) : trans L a ≫ f = f :=
  (L.mul f _ _).property

theorem comp_trans (a : SchemeHomOver (𝟙 (Spec (.of k))) f) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of k)) (x : T ⟶ G) (h : x ≫ f = t) :
    x ≫ trans L a = (L.mul t (constant t a) ⟨x, h⟩).val := by
  refine (congrArg Subtype.val (L.mul_natural f t x h (constant f a)
    ⟨𝟙 G, Category.id_comp _⟩)).trans ?_
  exact L.mul_val_congr ((Category.assoc x f a.val).symm.trans (congrArg (· ≫ a.val) h))
    (Category.comp_id _)

theorem undo (a : SchemeHomOver (𝟙 (Spec (.of k))) f) :
    trans L a ≫ trans L (L.inv _ a) = 𝟙 G := by
  rw [comp_trans L _ _ _ (trans_over L a)]
  have neg : constant f (L.inv _ a) = L.inv f (constant f a) :=
    L.inv_natural _ _ f (Category.comp_id _) a
  rw [neg]
  change (L.mul f _ (L.mul f (constant f a) ⟨𝟙 G, Category.id_comp _⟩)).val = _
  rw [← L.mul_assoc, L.inv_mul_cancel, L.one_mul]

/-- The automorphism given by left translation. -/
def shift (a : SchemeHomOver (𝟙 (Spec (.of k))) f) : G ≅ G where
  hom := trans L a
  inv := trans L (L.inv _ a)
  hom_inv_id := undo L a
  inv_hom_id := by
    let : Group (SchemeHomOver (𝟙 (Spec (.of k))) f) := L.pointGroup _
    have e : L.inv _ (L.inv _ a) = a := inv_inv a
    simpa only [e] using undo L (L.inv _ a)

/-- View a test point of the subgroup in the ambient group. -/
abbrev ipt {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (a : SchemeHomOver t (i ≫ f)) :=
  NeronModelInfra.schemeHomOverComp a (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)

theorem ipt_coe {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (a : SchemeHomOver t (i ≫ f)) :
    (ipt i a).val = a.val ≫ i := rfl

theorem ipt_mul (hi : LN.IsHom L ⟨i, rfl⟩) {T : Scheme.{u}} (t : T ⟶ Spec (.of k))
    (a b : SchemeHomOver t (i ≫ f)) :
    ipt i (LN.mul t a b) = L.mul t (ipt i a) (ipt i b) := hi.mul t a b

theorem ipt_inv (hi : LN.IsHom L ⟨i, rfl⟩) {T : Scheme.{u}} (t : T ⟶ Spec (.of k))
    (a : SchemeHomOver t (i ≫ f)) :
    ipt i (LN.inv t a) = L.inv t (ipt i a) := hi.inv t a

/-- Pair points of the subgroup and the slice over the same base point. -/
def pairNS {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (a : SchemeHomOver t (i ≫ f))
    (s : T ⟶ S) (hs : s ≫ j ≫ f = t) :=
  pullback.lift (f := i ≫ f) (g := j ≫ f) a.val s (a.property.trans hs.symm)

theorem pairNS_fst {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (a : SchemeHomOver t (i ≫ f))
    (s : T ⟶ S) (hs : s ≫ j ≫ f = t) :
    pairNS i j a s hs ≫ pullback.fst _ _ = a.val := pullback.lift_fst _ _ _

theorem pairNS_snd {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (a : SchemeHomOver t (i ≫ f))
    (s : T ⟶ S) (hs : s ≫ j ≫ f = t) :
    pairNS i j a s hs ≫ pullback.snd _ _ = s := pullback.lift_snd _ _ _

/-- Map the slice factor into the ambient group. -/
abbrev productMap := pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
  ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)

/-- The action restricted to the slice. -/
abbrev amap := productMap i j ≫ L.action i

theorem amap_over : amap L i j ≫ f = pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f := by
  refine (Category.assoc _ _ _).trans ((congrArg (productMap i j ≫ ·) (L.action_over i)).trans ?_)
  rw [RelativeGroupLaw.actionSource, ← Category.assoc, pullback.lift_snd, Category.assoc]

theorem amap_over' : amap L i j ≫ f = pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f :=
  (amap_over L i j).trans pullback.condition.symm

theorem comp_amap {T : Scheme.{u}} (z : T ⟶ pullback (i ≫ f) (j ≫ f)) (t : T ⟶ Spec
    (CommRingCat.of k))
    (ht : z ≫ pullback.fst _ _ ≫ i ≫ f = t) :
    z ≫ amap L i j =
      (L.mul t (ipt i ⟨z ≫ pullback.fst _ _, by rw [Category.assoc]; exact ht⟩)
        ⟨z ≫ pullback.snd _ _ ≫ j, by
          rw [Category.assoc, Category.assoc, ← pullback.condition]; exact ht⟩).val := by
  have over : (z ≫ productMap i j) ≫ RelativeGroupLaw.actionSource f i = t := by
    rw [← L.action_over, Category.assoc, ← Category.assoc (productMap i j), amap_over']
    exact ht
  refine (Category.assoc _ _ _).symm.trans ((L.action_eval i _ t over).trans ?_)
  apply L.mul_val_congr
  · simp only [productMap, pullback.map, ipt_coe, Category.assoc, pullback.lift_fst_assoc,
      Category.id_comp]
  · exact (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (pullback.lift_snd _ _ _))

theorem pairNS_amap {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (n : SchemeHomOver t (i ≫ f))
    (s : T ⟶ S) (hs : s ≫ j ≫ f = t) :
    pairNS i j n s hs ≫ amap L i j =
      (L.mul t (ipt i n) ⟨s ≫ j, by rw [Category.assoc]; exact hs⟩).val := by
  refine (comp_amap L i j _ t ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ i ≫ f) (pairNS_fst i j n s hs)).trans n.property))).trans ?_
  exact L.mul_val_congr (congrArg (· ≫ i) (pairNS_fst i j n s hs))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (pairNS_snd i j n s hs)))

/-- Translation lifts through the action by translating just the subgroup factor. -/
theorem equivariant (hi : LN.IsHom L ⟨i, rfl⟩) (a : SchemeHomOver (𝟙 (Spec (.of k))) (i ≫ f)) :
    ∃ e : pullback (i ≫ f) (j ≫ f) ≅ pullback (i ≫ f) (j ≫ f),
      e.hom ≫ amap L i j = amap L i j ≫ (shift L (ipt i a)).hom ∧
      e.hom ≫ pullback.fst (i ≫ f) (j ≫ f) = pullback.fst _ _ ≫ trans LN a ∧
      e.hom ≫ pullback.snd (i ≫ f) (j ≫ f) = pullback.snd _ _ := by
  let p := pullback.fst (i ≫ f) (j ≫ f)
  let q := pullback.snd (i ≫ f) (j ≫ f)
  let t := p ≫ i ≫ f
  let n : SchemeHomOver t (i ≫ f) := ⟨p, rfl⟩
  have hq : q ≫ j ≫ f = t := pullback.condition.symm
  let d := pullback.map (i ≫ f) (j ≫ f) (i ≫ f) (j ≫ f) (shift LN a).hom (𝟙 S) (𝟙 _)
    ((Category.comp_id _).trans (trans_over LN a).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : IsIso d := by unfold d; infer_instance
  have dEq : d = pairNS i j (LN.mul t (constant t a) n) q hq := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans ((comp_trans LN a t p rfl).trans
        (pairNS_fst _ _ _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (pairNS_snd _ _ _ _ _).symm)
  have eq : pairNS i j n q hq = 𝟙 _ :=
    pullback.hom_ext ((pairNS_fst _ _ _ _ _).trans (Category.id_comp _).symm)
      ((pairNS_snd _ _ _ _ _).trans (Category.id_comp _).symm)
  have eval := pairNS_amap L i j n q hq
  rw [eq, Category.id_comp] at eval
  refine ⟨asIso d, ?_, pullback.lift_fst _ _ _,
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)⟩
  change d ≫ amap L i j = amap L i j ≫ trans L (ipt i a)
  rw [dEq, pairNS_amap, ipt_mul L i LN hi, L.mul_assoc,
    comp_trans L _ t _ (amap_over' L i j)]
  exact L.mul_val_congr (Category.assoc _ _ _) eval.symm

private theorem largestFiniteOpen {X Y : Scheme.{u}} (a : X ⟶ Y) :
    ∃ U : Y.Opens, IsFinite (a ∣_ U) ∧ ∀ V : Y.Opens, IsFinite (a ∣_ V) → V ≤ U := by
  have loc := AlgebraicGeometry.isZariskiLocalAtTarget_isFinite.{u}
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) := loc.toRespects
  let I := {V : Y.Opens // IsFinite (a ∣_ V)}
  let U : Y.Opens := ⨆ W : I, W.val
  refine ⟨U, ?_, fun V hv => le_iSup (fun W : I => W.val) ⟨V, hv⟩⟩
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  intro y
  have mem : y.val ∈ (⨆ W : I, W.val : Y.Opens) := y.property
  obtain ⟨W, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
  refine ⟨U.ι ⁻¹ᵁ W.val, hy, (MorphismProperty.arrow_mk_iso_iff @IsFinite
    (morphismRestrictRestrict a U (U.ι ⁻¹ᵁ W.val))).mpr ?_⟩
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (le_iSup (fun W : I => W.val) W)]
  exact W.property

private theorem invariant {X Y : Scheme.{u}} (a : X ⟶ Y) (U : Y.Opens)
    (finite : IsFinite (a ∣_ U)) (maximal : ∀ V : Y.Opens, IsFinite (a ∣_ V) → V ≤ U)
    (e : X ≅ X) (d : Y ≅ Y) (comm : e.hom ≫ a = a ≫ d.hom) : d.hom ⁻¹ᵁ U = U := by
  have loc := AlgebraicGeometry.isZariskiLocalAtTarget_isFinite.{u}
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) := loc.toRespects
  have stable (s : X ≅ X) (t : Y ≅ Y) (eq : s.hom ≫ a = a ≫ t.hom) : t.hom ⁻¹ᵁ U ≤ U := by
    apply maximal
    rw [← MorphismProperty.cancel_right_of_respectsIso @IsFinite _ (t.hom ∣_ U),
      ← morphismRestrict_comp]
    change IsFinite ((a ≫ t.hom) ∣_ U)
    exact (congrArg (fun g : X ⟶ Y => IsFinite (g ∣_ U)) eq).mp (by
      rw [morphismRestrict_comp]
      exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite
        (s.hom ∣_ a ⁻¹ᵁ U) (a ∣_ U)).mpr finite)
  apply le_antisymm (stable e d comm)
  have back := stable e.symm d.symm ((Iso.inv_comp_eq e).mpr
    (((Iso.eq_comp_inv d).mpr comm.symm).trans (Category.assoc _ _ _)))
  intro y hy
  change d.hom y ∈ U
  apply back
  change (d.hom ≫ d.inv) y ∈ U
  rw [d.hom_inv_id]
  exact hy

end

end AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus

universe u

theorem exists_opens_isFinite_morphismRestrict_action_slice_maximal_stable
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (_hEt : Etale (pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
              L.action i)) :
    ∃ U : G.Opens,
      IsFinite ((pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
              L.action i) ∣_ U) ∧
      (∀ W : G.Opens, IsFinite ((pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
              L.action i) ∣_ W) → W ≤ U) ∧
      (∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
        (L.mul f ⟨f ≫ n ≫ i, by
          rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G,
              Category.id_comp _⟩).val ⁻¹ᵁ U = U) := by
  obtain ⟨U, fin, largest⟩ := largestFiniteOpen (amap L i j)
  refine ⟨U, fin, largest, fun n hn => ?_⟩
  obtain ⟨e, eq, _⟩ := equivariant L i LN j hi ⟨n, hn⟩
  exact invariant _ U fin largest e _ eq

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus

universe u

/-- Restriction of a base change is the base change of the restriction. -/
private theorem finiteRestriction {X Y Z : Scheme.{u}} (a : X ⟶ Z) (b : Y ⟶ Z)
    (U : Z.Opens) (finite : IsFinite (a ∣_ U)) :
    IsFinite (pullback.snd a b ∣_ (b ⁻¹ᵁ U)) := by
  let W := b ⁻¹ᵁ U
  let p := pullback.snd a b ∣_ W
  let t := (pullback.snd a b ⁻¹ᵁ W).ι ≫ pullback.fst a b
  have outer : IsPullback t p a ((b ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι]
    exact (isPullback_morphismRestrict (pullback.snd a b) W).flip.paste_horiz
      (IsPullback.of_hasPullback a b)
  have right := (isPullback_morphismRestrict a U).flip
  have eq : t ≫ a = (p ≫ (b ∣_ U)) ≫ U.ι := outer.w.trans (Category.assoc _ _ _).symm
  let d := right.lift t (p ≫ (b ∣_ U)) eq
  have square : IsPullback d p (a ∣_ U) (b ∣_ U) := by
    refine IsPullback.of_right ?_ (right.lift_snd _ _ eq) right
    rw [show d ≫ (a ⁻¹ᵁ U).ι = t from right.lift_fst _ _ eq]
    exact outer
  exact MorphismProperty.of_isPullback square finite

/-- Translational stability can be checked once on the entire product
of the subgroup and the slice, before forming the relation. -/
private theorem stableProduct {k : Type u} [Field k] [IsAlgClosed k]
    {G N S : Scheme.{u}} {f : G ⟶ Spec (.of k)} (L : RelativeGroupLaw k f)
    (i : N ⟶ G) [LocallyOfFiniteType (i ≫ f)] (j : S ⟶ G)
    [LocallyOfFiniteType (j ≫ f)] (U : G.Opens)
    (stable : ∀ n : SchemeHomOver (𝟙 (Spec (.of k))) (i ≫ f), trans L (ipt i n) ⁻¹ᵁ U = U) :
    amap L i j ⁻¹ᵁ U = (pullback.snd (i ≫ f) (j ≫ f) ≫ j) ⁻¹ᵁ U := by
  let p := pullback.fst (i ≫ f) (j ≫ f)
  let q := pullback.snd (i ≫ f) (j ≫ f)
  let b := p ≫ i ≫ f
  have : JacobsonSpace ↥(pullback (i ≫ f) (j ≫ f)) := LocallyOfFiniteType.jacobsonSpace b
  have test (z : ↥(pullback (i ≫ f) (j ≫ f))) (hz : IsClosed {z}) :
      amap L i j z ∈ U ↔ j (q z) ∈ U := by
    let x := pointOfClosedPoint b z hz
    have hx : x ≫ b = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    let n : SchemeHomOver (𝟙 (Spec (.of k))) (i ≫ f) :=
      ⟨x ≫ p, (Category.assoc _ _ _).trans hx⟩
    have hj : (x ≫ q ≫ j) ≫ f = 𝟙 _ := by
      rw [Category.assoc, Category.assoc, ← pullback.condition]
      exact hx
    have he : x ≫ amap L i j = (x ≫ q ≫ j) ≫ trans L (ipt i n) := by
      rw [comp_amap L i j x _ hx, comp_trans L _ _ _ hj]
      exact L.mul_val_congr (Category.id_comp _).symm rfl
    let o : Spec (.of k) := IsLocalRing.closedPoint k
    have xz : x o = z := pointOfClosedPoint_apply b z hz o
    rw [← xz]
    change (x ≫ amap L i j) o ∈ U ↔ _
    rw [he]
    change j (q (x o)) ∈ trans L (ipt i n) ⁻¹ᵁ U ↔ _
    rw [stable]
  have incl (A B : (pullback (i ≫ f) (j ≫ f)).Opens)
      (h : ∀ z, IsClosed {z} → z ∈ A → z ∈ B) : A ≤ B := by
    intro z hz
    by_contra no
    obtain ⟨y, ⟨hy, out⟩, cl⟩ := nonempty_inter_closedPoints
      (Z := (A : Set _) ∩ (B : Set _)ᶜ) ⟨z, hz, no⟩
      (A.is_open'.isLocallyClosed.inter B.is_open'.isClosed_compl.isLocallyClosed)
    exact out (h y cl hy)
  exact le_antisymm (incl _ _ fun z hz => (test z hz).mp) (incl _ _ fun z hz => (test z hz).mpr)

theorem preimage_eq_preimage_and_isFinite_pullback_snd_action_slice_of_stable
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (_hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (U : G.Opens) (hUfin : IsFinite ((pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
              L.action i) ∣_ U))
    (hUstab : ∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
      (L.mul f ⟨f ≫ n ≫ i, by
          rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G,
              Category.id_comp _⟩).val ⁻¹ᵁ U = U) :
    (pullback.fst (pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
              L.action i) j ≫ pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ (j ⁻¹ᵁ U) =
        (pullback.snd (pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
              L.action i) j) ⁻¹ᵁ (j ⁻¹ᵁ U) ∧
      IsFinite ((pullback.snd (pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
              L.action i) j) ∣_ (j ⁻¹ᵁ U)) := by
  have : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h _
  have stable := stableProduct L i j U (fun n => hUstab n.val n.property)
  refine ⟨?_, finiteRestriction (amap L i j) j U hUfin⟩
  change pullback.fst (amap L i j) j ⁻¹ᵁ ((pullback.snd (i ≫ f) (j ≫ f) ≫ j) ⁻¹ᵁ U) = _
  rw [← stable]
  change (pullback.fst (amap L i j) j ≫ amap L i j) ⁻¹ᵁ U = _
  rw [pullback.condition] ; rfl

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace AbelianVarieties.NOSProofs.SliceEquivalence.SliceRelation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus

universe u

noncomputable section

variable {k : Type u} [Field k] {G N S : Scheme.{u}} {f : G ⟶ Spec (.of k)}
  (L : RelativeGroupLaw k f) (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) (j : S ⟶ G)

theorem comp_action {T : Scheme.{u}} (α : T ⟶ pullback (i ≫ f) f) (t : T ⟶ Spec (CommRingCat.of k))
    (ht : α ≫ pullback.fst _ _ ≫ i ≫ f = t) :
    α ≫ L.action i =
      (L.mul t (ipt i ⟨α ≫ pullback.fst _ _, by rw [Category.assoc]; exact ht⟩)
        ⟨α ≫ pullback.snd _ _, by rw [Category.assoc, ← pullback.condition]; exact ht⟩).val := by
  refine (L.action_eval i α t ?_).trans (L.mul_val_congr (Category.assoc _ _ _).symm rfl)
  exact (congrArg (α ≫ ·) (pullback.condition (f := i ≫ f) (g := f)).symm).trans ht

variable (hi : LN.IsHom L ⟨i, rfl⟩)

include hi in
theorem pairNS_mul_amap {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (m n : SchemeHomOver t (i ≫ f))
    (s : T ⟶ S) (hs : s ≫ j ≫ f = t) :
    pairNS i j (LN.mul t m n) s hs ≫ amap L i j =
      (L.mul t (ipt i m) ⟨pairNS i j n s hs ≫ amap L i j, by
        rw [pairNS_amap]; exact (L.mul t _ _).property⟩).val := by
  refine (pairNS_amap L i j (LN.mul t m n) s hs).trans ?_
  have mult : ipt i (LN.mul t m n) = L.mul t (ipt i m) (ipt i n) := hi.mul t m n
  rw [mult, L.mul_assoc]
  exact L.mul_val_congr rfl (pairNS_amap L i j n s hs).symm

theorem eq_pairNS {T : Scheme.{u}} (z : T ⟶ pullback (i ≫ f) (j ≫ f)) (t : T ⟶ Spec
    (CommRingCat.of k))
    (ht : z ≫ pullback.fst _ _ ≫ i ≫ f = t) :
    z = pairNS i j (t := t) ⟨z ≫ pullback.fst _ _, by rw [Category.assoc]; exact ht⟩
      (z ≫ pullback.snd _ _)
      (by rw [Category.assoc, ← pullback.condition]; exact ht) := by
  apply pullback.hom_ext
  · rw [pairNS_fst]
  · rw [pairNS_snd]

/-- Source projection of the relation on the slice. -/
abbrev q₁ := pullback.fst (amap L i j) j ≫ pullback.snd (i ≫ f) (j ≫ f)
/-- Target projection of the relation on the slice. -/
abbrev q₂ := pullback.snd (amap L i j) j

/-- Restrict the target projection to the inverse image under the source. -/
abbrev r₂ (V : S.Opens) (e : q₁ L i j ⁻¹ᵁ V = q₂ L i j ⁻¹ᵁ V) :=
  ((pullback (amap L i j) j).isoOfEq e).hom ≫ (q₂ L i j ∣_ V)

open SchemeTheory.Descent.InvariantAffineDescent
include hi in
/-- First induce the orbit relation along the chart and then restrict
both projections to the invariant open using the general descent lemma. -/
theorem restricted [IsClosedImmersion i] (V : S.Opens)
    (stable : q₁ L i j ⁻¹ᵁ V = q₂ L i j ⁻¹ᵁ V) :
    (∀ {T : Scheme.{u}} (a b : T ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme),
      a ≫ (q₁ L i j ∣_ V) = b ≫ (q₁ L i j ∣_ V) →
      a ≫ r₂ L i j V stable = b ≫ r₂ L i j V stable → a = b) ∧
    (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ V.toScheme =>
      ∃ a : T ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme,
        a ≫ (q₁ L i j ∣_ V) = x ∧ a ≫ r₂ L i j V stable = y) := by
  let m := pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  let p := pullback.snd (i ≫ f) (j ≫ f)
  let d := pullback.fst (amap L i j) j
  have sq : IsPullback m p (pullback.snd (i ≫ f) f) j := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback (i ≫ f) f)
    rw [show m ≫ pullback.fst (i ≫ f) f = pullback.fst (i ≫ f) (j ≫ f) ≫ 𝟙 N from
      pullback.lift_fst _ _ _,
      Category.comp_id]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨_, _, unique, rel⟩ := L.action_shear_and_equivalence_of_isClosedImmersion i LN hi
  have source : (d ≫ m) ≫ pullback.snd (i ≫ f) f = q₁ L i j ≫ j :=
    (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) sq.w).trans (Category.assoc _ _ _).symm)
  have target : (d ≫ m) ≫ L.action i = q₂ L i j ≫ j :=
    (Category.assoc _ _ _).trans pullback.condition
  apply AlgebraicGeometry.Scheme.equivalenceRelation_restrict
  · intro T a b e₁ e₂
    have arrow : a ≫ d ≫ m = b ≫ d ≫ m := by
      apply unique
      · rw [Category.assoc, source, ← Category.assoc, e₁,
          Category.assoc, ← source, ← Category.assoc]
      · rw [Category.assoc, target, ← Category.assoc, e₂,
          Category.assoc, ← target, ← Category.assoc]
    refine pullback.hom_ext (sq.hom_ext ?_ ?_) e₂
    · simpa only [Category.assoc] using arrow
    · exact (Category.assoc _ _ _).trans (e₁.trans (Category.assoc _ _ _).symm)
  · intro T
    let R (x y : T ⟶ S) := ∃ a : T ⟶ pullback (amap L i j) j, a ≫ q₁ L i j = x ∧ a ≫ q₂ L i j = y
    have test (x y : T ⟶ S) : R x y ↔ ∃ a : T ⟶ pullback (i ≫ f) f,
        a ≫ pullback.snd (i ≫ f) f = x ≫ j ∧ a ≫ L.action i = y ≫ j := by
      constructor
      · rintro ⟨a, rfl, rfl⟩
        exact ⟨a ≫ d ≫ m, by rw [Category.assoc, source, Category.assoc, q₁,
          Category.assoc, Category.assoc],
          by rw [Category.assoc, target, Category.assoc]⟩
      · rintro ⟨a, h₁, h₂⟩
        let v := sq.lift a x h₁
        have e : v ≫ amap L i j = y ≫ j :=
          (Category.assoc v m (L.action i)).symm.trans
            ((congrArg (· ≫ L.action i) (sq.lift_fst a x h₁)).trans h₂)
        exact ⟨pullback.lift v y e, (pullback.lift_fst_assoc _ _ _ _).trans
          (sq.lift_snd _ _ _), pullback.lift_snd _ _ _⟩
    exact ⟨fun x => (test x x).mpr ((rel T).refl _),
      fun h => (test _ _).mpr ((rel T).symm ((test _ _).mp h)),
      fun h k => (test _ _).mpr ((rel T).trans ((test _ _).mp h) ((test _ _).mp k))⟩

end

end AbelianVarieties.NOSProofs.SliceEquivalence.SliceRelation
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TopologicalSpace
open AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus

universe u

/-- An open quasi-finite map meets its finite locus. Choose the generic
point of a component through an image point, so that no passage to an
irreducible open subscheme is necessary. -/
private theorem meetsFiniteLocus {X Y : Scheme.{u}} [Nonempty X] (a : X ⟶ Y)
    [IsSeparated a] [QuasiCompact a] [Etale a] (U : Y.Opens)
    (largest : ∀ V : Y.Opens, IsFinite (a ∣_ V) → V ≤ U) :
    ∃ x : X, a x ∈ U := by
  have : LocallyQuasiFinite a := (AlgebraicGeometry.locallyQuasiFinite_of_etale a).2
  let x := Classical.arbitrary X
  let C : irreducibleComponents Y :=
    ⟨irreducibleComponent (a x), irreducibleComponent_mem_irreducibleComponents _⟩
  let η := genericPoints.ofComponent C
  have sp : η.val ⤳ a x :=
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  obtain ⟨z, hz⟩ := sp.mem_open (Scheme.Hom.isOpenMap a).isOpen_range ⟨x, rfl⟩
  obtain ⟨V, mem, finite⟩ :=
    (finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict a η.val η.property).mp
      (a.finite_preimage_singleton η.val)
  exact ⟨z, by rw [hz]; exact largest V.val finite mem⟩

theorem exists_base_mem_of_forall_isFinite_morphismRestrict_le_of_stable
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (_hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (U : G.Opens) (hU : ∀ W : G.Opens, IsFinite ((pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f
        (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
              L.action i) ∣_ W) → W ≤ U)
    (hUstab : ∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
      (L.mul f ⟨f ≫ n ≫ i, by
          rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G,
              Category.id_comp _⟩).val ⁻¹ᵁ U = U) :
    ∃ s : S, j.base s ∈ U := by
  let a := amap L i j
  have : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h _
  have : IsSeparated (a ≫ f) := by rw [amap_over]; infer_instance
  have : QuasiCompact (a ≫ f) := by rw [amap_over]; infer_instance
  have : QuasiCompact a := QuasiCompact.of_comp a f
  have : IsSeparated a := IsSeparated.of_comp a f
  let s := Classical.arbitrary S
  let sec : S ⟶ pullback (i ≫ f) (j ≫ f) := pullback.lift (LN.one (j ≫ f)).val (𝟙 S)
    ((LN.one (j ≫ f)).property.trans (Category.id_comp (j ≫ f)).symm)
  have : Nonempty ↥(pullback (i ≫ f) (j ≫ f)) := ⟨sec s⟩
  obtain ⟨x, hx⟩ := meetsFiniteLocus a U hU
  change x ∈ amap L i j ⁻¹ᵁ U at hx
  rw [stableProduct L i j U (fun n => hUstab n.val n.property)] at hx
  exact ⟨pullback.snd (i ≫ f) (j ≫ f) x, hx⟩

end GoodReductionJacobian.RelativeGroupLaw
end

section
namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

open AbelianVarieties.NOSProofs.FiniteSliceLocus.FiniteLocus (amap)
open AbelianVarieties.NOSProofs.SliceEquivalence.SliceRelation

/-- Symmetry evaluated on the universal pair supplies an endomorphism of the
relation. Joint monicity makes it its own inverse. -/
private theorem relation_flip {R X : Scheme.{u}} (p q : R ⟶ X)
    (joint : ∀ {T : Scheme.{u}} (x y : T ⟶ R), x ≫ p = y ≫ p → x ≫ q = y ≫ q → x = y)
    (eqv : _root_.Equivalence fun x y : R ⟶ X => ∃ a : R ⟶ R, a ≫ p = x ∧ a ≫ q = y) :
    ∃ e : R ≅ R, e.hom ≫ q = p := by
  have witness : ∃ a : R ⟶ R, a ≫ p = p ∧ a ≫ q = q :=
    ⟨𝟙 R, Category.id_comp _, Category.id_comp _⟩
  obtain ⟨a, ha, hb⟩ := @eqv.symm p q witness
  have invol : a ≫ a = 𝟙 R := by
    apply joint
    · rw [Category.assoc, ha, hb, Category.id_comp]
    · rw [Category.assoc, hb, ha, Category.id_comp]
  exact ⟨⟨a, a, invol, invol⟩, hb⟩

theorem exists_opens_saturated_finiteLocallyFree_sliceRelation_of_etale
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)] (hi : LN.IsHom L ⟨i, rfl⟩)
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (amap L i j)) :
    ∃ (V : S.Opens) (hV : q₁ L i j ⁻¹ᵁ V = q₂ L i j ⁻¹ᵁ V),
      Nonempty V.toScheme ∧
      IsFinite (q₁ L i j ∣_ V) ∧ Flat (q₁ L i j ∣_ V) ∧
        LocallyOfFinitePresentation (q₁ L i j ∣_ V) ∧
      IsFinite (r₂ L i j V hV) ∧ Flat (r₂ L i j V hV) ∧
        LocallyOfFinitePresentation (r₂ L i j V hV) ∧
      (∀ {T : Scheme.{u}} (x y : T ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme),
        x ≫ (q₁ L i j ∣_ V) = y ≫ (q₁ L i j ∣_ V) →
        x ≫ r₂ L i j V hV = y ≫ r₂ L i j V hV → x = y) ∧
      (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ V.toScheme =>
        ∃ a : T ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme, a ≫ (q₁ L i j ∣_ V) = x ∧ a ≫ r₂ L i j V hV = y) ∧
      (∀ x : V.toScheme, ∃ W : V.toScheme.Opens, IsAffineOpen W ∧
        ∀ r : (q₁ L i j ⁻¹ᵁ V).toScheme,
          (q₁ L i j ∣_ V).base r = x → (r₂ L i j V hV).base r ∈ W) := by
  obtain ⟨U, finiteU, maximal, stable⟩ :=
    exists_opens_isFinite_morphismRestrict_action_slice_maximal_stable k f L g i LN h hi S j hEt
  obtain ⟨s, hs⟩ := exists_base_mem_of_forall_isFinite_morphismRestrict_le_of_stable
    k f L g i LN h hi S j hEt U maximal stable
  obtain ⟨hV, finiteV⟩ := preimage_eq_preimage_and_isFinite_pullback_snd_action_slice_of_stable
    k f L g i LN h hi S j U finiteU stable
  let V := j ⁻¹ᵁ U
  let p := q₁ L i j ∣_ V
  let q := r₂ L i j V hV
  have : IsFinite (q₂ L i j ∣_ V) := finiteV
  have : IsFinite q := by unfold q r₂; infer_instance
  have : Etale q := by unfold q r₂ q₂; infer_instance
  obtain ⟨joint, equiv⟩ := restricted L i LN j hi V hV
  obtain ⟨e, he⟩ := relation_flip p q joint (equiv _)
  have : IsFinite p := by rw [← he]; infer_instance
  have : Etale p := by rw [← he]; infer_instance
  refine ⟨V, hV, ⟨⟨s, hs⟩⟩, ‹IsFinite p›, inferInstanceAs (Flat p),
    inferInstanceAs (LocallyOfFinitePresentation p), ‹IsFinite q›, inferInstanceAs (Flat q),
    inferInstanceAs (LocallyOfFinitePresentation q), joint,
    equiv, ?_⟩
  intro x
  have finiteOrbit := (p.finite_preimage_singleton x).image q.base
  obtain ⟨W, affine, mem⟩ :=
    exists_isAffineOpen_subset_of_finite_of_isAffine (X := S) V _ finiteOrbit
  exact ⟨W, affine, fun r hr => mem ⟨r, hr, rfl⟩⟩

end GoodReductionJacobian.RelativeGroupLaw
end
