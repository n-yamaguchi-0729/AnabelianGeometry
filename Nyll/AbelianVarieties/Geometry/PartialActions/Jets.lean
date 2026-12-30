/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Nyll.AbelianVarieties.Geometry.PartialActions.Basic
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebraCriteria
public import Nyll.SchemeTheory.LocalGeometry.FormalNeighborhoods
import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Nyll.SchemeTheory.LocalGeometry.StalkPullbacks
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Action
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.IrreducibleIdentityComponentIndex
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.Affine.SpecFlatBaseChangeSections
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Infinitesimal partial actions

First-order group-law identities control the action on infinitesimal neighborhoods.
The resulting compatible finite-dimensional representations detect trivial action on jets.
-/

@[expose] public section

/-- The canonical field point with its scheme carrier retained for stalk calculations. -/
noncomputable def fieldSpecPoint (k : Type*) [Field k] :
    AlgebraicGeometry.Spec (CommRingCat.of k) := IsLocalRing.closedPoint k

namespace AbelianVarieties.NOSProofs.GroupLawFirstJets.FirstOrderGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing

universe u

section Algebra

variable {B A : Type*} [CommRing B] [CommRing A] [IsLocalRing B] [IsLocalRing A]

/-- A coordinate ideal is killed by the opposite restriction. If it is
also killed by its own restriction, each term has order at least two. -/
private theorem coordinateIdeal (i : B →+* A) (r s : A →+* B)
    (split : ∀ b, r (i b) = b) (cross : ∀ b ∈ maximalIdeal B, s (i b) = 0)
    (x : A) (hx : x ∈ (maximalIdeal B).map i) :
    s x = 0 ∧ x - i (r x) ∈ maximalIdeal A ^ 2 := by
  have localize : (maximalIdeal B).map i ≤ maximalIdeal A := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change i b ∈ maximalIdeal A
    rw [mem_maximalIdeal, mem_nonunits_iff] at hb ⊢
    exact fun hu => hb (by simpa only [split] using hu.map r)
  have killed : (maximalIdeal B).map i ≤ RingHom.ker s :=
    Ideal.map_le_iff_le_comap.mpr fun b hb => cross b hb
  refine ⟨killed hx, ?_⟩
  refine Submodule.span_induction (p := fun z _ => z - i (r z) ∈ maximalIdeal A ^ 2)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b, _, rfl⟩
    rw [split, sub_self]
    exact Ideal.zero_mem _
  · rw [map_zero, map_zero, sub_self]
    exact Ideal.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ ha hb
  · intro c a ha ih
    have hc : c - i (r c) ∈ maximalIdeal A := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have bad := hu.map r
      rw [map_sub, split, sub_self] at bad
      exact not_isUnit_zero bad
    change c * a - i (r (c * a)) ∈ _
    rw [map_mul, map_mul, show c * a - i (r c) * i (r a) =
        (c - i (r c)) * a + i (r c) * (a - i (r a)) by ring]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ ih)
    rw [pow_two]
    exact Ideal.mul_mem_mul hc (localize ha)

/-- Splitting the maximal ideal into coordinate ideals reduces the
cotangent calculation to two independent restrictions. -/
private theorem detect (i j : B →+* A) (r s : A →+* B)
    (span : maximalIdeal A ≤ (maximalIdeal B).map i ⊔ (maximalIdeal B).map j)
    (ri : ∀ b, r (i b) = b) (sj : ∀ b, s (j b) = b)
    (rj : ∀ b ∈ maximalIdeal B, r (j b) = 0) (si : ∀ b ∈ maximalIdeal B, s (i b) = 0)
    {z : A} (hz : z ∈ maximalIdeal A) (hr : r z = 0) (hs : s z = 0) :
    z ∈ maximalIdeal A ^ 2 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (span hz)
  obtain ⟨sx, dx⟩ := coordinateIdeal i r s ri si x hx
  obtain ⟨ry, dy⟩ := coordinateIdeal j s r sj rj y hy
  rw [map_add, ry, add_zero] at hr
  rw [map_add, sx, zero_add] at hs
  rw [hr, map_zero, sub_zero] at dx
  rw [hs, map_zero, sub_zero] at dy
  exact Ideal.add_mem _ dx dy

end Algebra

noncomputable section

variable {X Y Z : Scheme.{u}}

/-- Stalk pullback for pointed maps, by elimination of the point equality. -/
def atPoint (g : X ⟶ Y) {x : X} {y : Y} (h : g x = y) :
    Y.presheaf.stalk y →+* X.presheaf.stalk x := by
  subst y
  exact (g.stalkMap x).hom

theorem localAt (g : X ⟶ Y) {x : X} {y : Y} (h : g x = y)
    {b : Y.presheaf.stalk y} (hb : b ∈ maximalIdeal _) :
    atPoint g h b ∈ maximalIdeal _ := by
  subst y
  exact map_nonunit (g.stalkMap x).hom b hb

theorem coordinateMap (g : X ⟶ Y) {x : X} {y : Y} (h : g x = y) :
    (maximalIdeal _).map (g.stalkMap x).hom = (maximalIdeal _).map (atPoint g h) := by
  subst y
  rfl

theorem composeAt (g : X ⟶ Y) (f : Y ⟶ Z) {x : X} {y : Y} {z : Z}
    (hg : g x = y) (hf : f y = z) (b : Z.presheaf.stalk z) :
    atPoint g hg (atPoint f hf b) =
      atPoint (g ≫ f) (by rw [Scheme.Hom.comp_apply, hg, hf]) b := by
  subst z
  subst y
  change (g.stalkMap x).hom ((f.stalkMap (g x)).hom b) = ((g ≫ f).stalkMap x).hom b
  rw [Scheme.Hom.stalkMap_comp]
  rfl

theorem retractAt (g : X ⟶ Y) (f : Y ⟶ X) {x : X} {y : Y}
    (hg : g x = y) (hf : f y = x) (retract : g ≫ f = 𝟙 _) (b : X.presheaf.stalk x) :
    atPoint g hg (atPoint f hf b) = b := by
  rw [composeAt]
  suffices ∀ (v : X ⟶ X) (h : v x = x), v = 𝟙 _ → atPoint v h b = b from
    this (g ≫ f) (by rw [Scheme.Hom.comp_apply, hg, hf]) retract
  intro v h hv
  subst v
  obtain ⟨W, hw, s, rfl⟩ := X.presheaf.exists_germ_eq b
  change (𝟙 X : X ⟶ X).stalkMap x (X.presheaf.germ W x hw s) = _
  erw [Scheme.Hom.germ_stalkMap_apply]
  rfl

theorem onSection (g : X ⟶ Y) {x : X} {y : Y} (h : g x = y)
    {U : Y.Opens} {W : X.Opens} (inc : W ≤ g ⁻¹ᵁ U) (hx : x ∈ W) (hy : y ∈ U)
    (s : Γ(Y, U)) :
    (X.presheaf.germ W x hx).hom ((g.appLE U W inc).hom s) =
      atPoint g h ((Y.presheaf.germ U y hy).hom s) := by
  subst y
  change X.presheaf.germ W x hx (g.appLE U W inc s) =
    g.stalkMap x (Y.presheaf.germ U (g x) hy s)
  rw [Scheme.Hom.germ_stalkMap_apply]
  simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    TopCat.Presheaf.germ_res_apply]

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f)

/-- The group operation on the universal pair. -/
def mulMap : pullback f f ⟶ G :=
  (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩
    ⟨pullback.snd f f, pullback.condition.symm⟩).val

/-- Origin of the product. -/
def unitPair : Spec (CommRingCat.of k) ⟶ pullback f f :=
  pairOverBase (L.one (𝟙 _)) (L.one (𝟙 _))

theorem evaluate {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (a b : SchemeHomOver t f) : pairOverBase a b ≫ mulMap f L = (L.mul t a b).val := by
  have base : pairOverBase a b ≫ pullback.fst f f ≫ f = t := by
    rw [pullback.lift_fst_assoc, a.property]
  have nat := L.mul_natural _ t (pairOverBase a b) base
    ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
  refine (congrArg Subtype.val nat).trans ?_
  apply L.mul_val_congr
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

theorem unitPair_mulMap : unitPair f L ≫ mulMap f L = (L.one (𝟙 _)).val :=
  (evaluate f L (L.one (𝟙 _)) (L.one (𝟙 _))).trans (congrArg Subtype.val (L.one_mul _ _))

theorem throughOrigin (a b : SchemeHomOver f f)
    (ha : (L.one (𝟙 _)).val ≫ a.val = (L.one (𝟙 _)).val)
    (hb : (L.one (𝟙 _)).val ≫ b.val = (L.one (𝟙 _)).val) :
    (L.one (𝟙 _)).val ≫ pairOverBase a b = unitPair f L := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ha, unitPair, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, hb, unitPair, pullback.lift_snd]

/-- A composite through the rational point kills the maximal ideal. -/
theorem constantAt (g : G ⟶ Y) (v : Y ⟶ G) {e : G} {z : Y}
    (hg : g e = z) (hv : v z = e) (c : Spec (CommRingCat.of k) ⟶ G)
    (hc : c (fieldSpecPoint k) = e) (fac : g ≫ v = f ≫ c)
    (b : G.presheaf.stalk e) (hb : b ∈ maximalIdeal _) :
    atPoint g hg (atPoint v hv b) = 0 := by
  have pt : f e = fieldSpecPoint k := Subsingleton.elim _ _
  have zero : atPoint c hc b = 0 := by
    have field : IsField ((Spec (CommRingCat.of k)).presheaf.stalk (fieldSpecPoint k)) :=
      MulEquiv.isField (Field.toIsField k)
        (stalkClosedPointIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv
    have mem := localAt c hc hb
    rw [isField_iff_maximalIdeal_eq.mp field] at mem
    exact mem
  have eq : ∀ (w : G ⟶ G) (h : w e = e), w = f ≫ c →
      atPoint w h b = atPoint f pt (atPoint c hc b) := by
    intro w h hw
    subst w
    exact (composeAt f c pt hc b).symm
  rw [composeAt, eq _ _ fac, zero, map_zero]

/-- The differential is determined by its restrictions to the two axes. -/
theorem firstOrder {e : G} {z : ↑(pullback f f)}
    (he : (L.one (𝟙 _)).val (fieldSpecPoint k) = e)
    (hz : unitPair f L (fieldSpecPoint k) = z)
    (hm : mulMap f L z = e) (hl : pullback.fst f f z = e) (hr : pullback.snd f f z = e)
    (b : G.presheaf.stalk e) (hb : b ∈ maximalIdeal _) :
    atPoint (mulMap f L) hm b - atPoint (pullback.fst f f) hl b -
      atPoint (pullback.snd f f) hr b ∈ maximalIdeal _ ^ 2 := by
  subst z
  let c := (L.one (𝟙 _)).val
  let a := schemeHomOverId f
  let o := L.one f
  have factor : o.val = f ≫ c :=
    congrArg Subtype.val (L.one_natural _ f f (Category.comp_id f)).symm
  have fixed : c ≫ o.val = c := by
    rw [factor, ← Category.assoc, show c ≫ f = 𝟙 _ from (L.one (𝟙 _)).property,
      Category.id_comp]
  have fixedId : c ≫ a.val = c := Category.comp_id c
  let l := pairOverBase a o
  let r := pairOverBase o a
  have axis (w : G ⟶ pullback f f) (h : c ≫ w = unitPair f L) :
      w e = unitPair f L (fieldSpecPoint k) := by
    rw [← he, ← Scheme.Hom.comp_apply]
    exact congrArg (fun u : Spec (CommRingCat.of k) ⟶ pullback f f => u (fieldSpecPoint k)) h
  have h₁ := axis l (throughOrigin f L a o fixedId fixed)
  have h₂ := axis r (throughOrigin f L o a fixed fixedId)
  have left : l ≫ mulMap f L = 𝟙 _ :=
    (evaluate f L a o).trans (congrArg Subtype.val (L.mul_one f a))
  have right : r ≫ mulMap f L = 𝟙 _ :=
    (evaluate f L o a).trans (congrArg Subtype.val (L.one_mul f a))
  have orth₁ := constantAt f l (pullback.snd f f) h₁ hr c he
    ((pullback.lift_snd _ _ _).trans factor)
  have orth₂ := constantAt f r (pullback.fst f f) h₂ hl c he
    ((pullback.lift_fst _ _ _).trans factor)
  refine detect (atPoint _ hl) (atPoint _ hr) (atPoint _ h₁) (atPoint _ h₂) ?_
    (retractAt l _ h₁ hl (pullback.lift_fst _ _ _))
    (retractAt r _ h₂ hr (pullback.lift_snd _ _ _)) orth₁ orth₂ ?_ ?_ ?_
  · rw [← coordinateMap _ hl, ← coordinateMap _ hr]
    exact le_of_eq (maximalIdeal_stalk_pullback_eq_map_stalkMap_fst_sup_map_stalkMap_snd_of_section
      f f c (L.one (𝟙 _)).property c (L.one (𝟙 _)).property)
  · exact Ideal.sub_mem _ (Ideal.sub_mem _ (localAt _ hm hb) (localAt _ hl hb)) (localAt _ hr hb)
  · rw [map_sub, map_sub, retractAt l _ h₁ hm left, retractAt l _ h₁ hl (pullback.lift_fst _ _ _),
      orth₁ b hb, sub_self, sub_zero]
  · rw [map_sub, map_sub, retractAt r _ h₂ hm right, retractAt r _ h₂ hr (pullback.lift_snd _ _ _),
      orth₂ b hb, sub_zero, sub_self]

end
end AbelianVarieties.NOSProofs.GroupLawFirstJets.FirstOrderGroupLaw


namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory.Limits hiding pair
open CategoryTheory AlgebraicGeometry NeronModelInfra
open _root_.GoodReductionJacobian
open AbelianVarieties.NOSProofs.GroupLawFirstJets.FirstOrderGroupLaw

theorem germ_mul_sub_fst_sub_snd_mem_maximalIdeal_sq
    {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
        (L : RelativeGroupLaw k f)
    (U : G.Opens) (W : (pullback f f).Opens)
    (hWm : W ≤ (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f,
        pullback.condition.symm⟩).val ⁻¹ᵁ U)
    (hW₁ : W ≤ pullback.fst f f ⁻¹ᵁ U) (hW₂ : W ≤ pullback.snd f f ⁻¹ᵁ U)
    (he : (L.one (𝟙 (Spec (CommRingCat.of k)))).val (fieldSpecPoint k) ∈ U)
    (hee : pullback.lift (L.one (𝟙 (Spec (CommRingCat.of k)))).val (L.one (𝟙 (Spec
        (CommRingCat.of k)))).val rfl
      (fieldSpecPoint k) ∈ W)
    (φ : Γ(G, U)) (hφ : (G.presheaf.germ U _ he).hom φ ∈ IsLocalRing.maximalIdeal
        (G.presheaf.stalk _)) :
    ((pullback f f).presheaf.germ W _ hee).hom
        (((L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f,
            pullback.condition.symm⟩).val.appLE U W hWm).hom φ
          - ((pullback.fst f f).appLE U W hW₁).hom φ - ((pullback.snd f f).appLE U W hW₂).hom φ)
      ∈ IsLocalRing.maximalIdeal ((pullback f f).presheaf.stalk _) ^ 2 := by
  let e := (L.one (𝟙 _)).val (fieldSpecPoint k)
  let z := unitPair f L (fieldSpecPoint k)
  have point (g : pullback f f ⟶ G) (h : unitPair f L ≫ g = (L.one (𝟙 _)).val) :
      g z = e := by
    unfold z e
    rw [← Scheme.Hom.comp_apply, h]
  have left := point (pullback.fst f f) (pullback.lift_fst _ _ _)
  have right := point (pullback.snd f f) (pullback.lift_snd _ _ _)
  have prod := point (mulMap f L) (unitPair_mulMap f L)
  change ((pullback f f).presheaf.germ W z hee).hom
    (((mulMap f L).appLE U W hWm).hom φ - ((pullback.fst f f).appLE U W hW₁).hom φ -
      ((pullback.snd f f).appLE U W hW₂).hom φ) ∈ IsLocalRing.maximalIdeal _ ^ 2
  rw [map_sub, map_sub, onSection _ prod hWm hee he, onSection _ left hW₁ hee he,
    onSection _ right hW₂ hee he]
  exact firstOrder f L rfl rfl prod left right _ hφ

end GoodReductionJacobian.RelativeGroupLaw

namespace AbelianVarieties.NOSProofs.JetFaithfulness

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory.Limits hiding pair
open GoodReductionJacobian.PartialAction
open AbelianVarieties.NOSProofs.InfinitesimalSections.AlgebraicGeometry.InfinitesimallyConstantH1
  (fst_injective_of_section)
open AbelianVarieties.NOSProofs.PartialActionTransport
open GoodReductionJacobian.PartialAction.OpTransport
  (geometricallyIrreducible)

universe u

variable {k : Type u} [Field k] {G P T : Scheme.{u}} {f : G ⟶ Spec (.of k)}
  {p : P ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)}

noncomputable section

/-- The order n test at a point, with order one its residue field. -/
abbrev jet {X : Scheme.{u}} (x : X) (n : ℕ) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal
    (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x

theorem jetOrigin (b : Spec (.of k) ⟶ P) (n : ℕ) (hn : n ≠ 0) :
    ∃ σ : Spec (.of k) ⟶ Spec (.of (P.presheaf.stalk (b (fieldSpecPoint k)) ⧸
      IsLocalRing.maximalIdeal (P.presheaf.stalk (b (fieldSpecPoint k))) ^ n)),
      σ ≫ jet (b (fieldSpecPoint k)) n = b := by
  let e := Scheme.stalkClosedPointTo b
  have : IsLocalHom e.hom := Scheme.isLocalHom_stalkClosedPointTo' b
  let I := IsLocalRing.maximalIdeal (P.presheaf.stalk (b (fieldSpecPoint k))) ^ n
  have ker : I ≤ RingHom.ker e.hom := by
    intro a ha
    have bad := map_nonunit e.hom a (Ideal.pow_le_self hn ha)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at bad
    exact bad
  let q := CommRingCat.ofHom (Ideal.Quotient.lift I e.hom (fun _ hb => ker hb))
  refine ⟨Spec.map q, ?_⟩
  rw [jet, ← Category.assoc, ← Spec.map_comp]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk b

/-- Jet maps are functorial since a local homomorphism preserves every
power of the maximal ideal. -/
private theorem jetFactor {X : Scheme.{u}} (g : X ⟶ P) (x : X) (y : P) (hy : g x = y) (n : ℕ) :
    ∃ r : Spec (.of (X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n)) ⟶
        Spec (.of (P.presheaf.stalk y ⧸ IsLocalRing.maximalIdeal (P.presheaf.stalk y) ^ n)),
      r ≫ jet y n = jet x n ≫ g := by
  subst y
  let m := IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  let h := (g.stalkMap x).hom
  have incl : IsLocalRing.maximalIdeal (P.presheaf.stalk (g x)) ≤ m.comap h :=
    fun a ha => map_nonunit (g.stalkMap x).hom a ha
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.quotientMap (m ^ n) h
    ((Ideal.pow_right_mono incl n).trans (Ideal.le_comap_pow _ n)))), ?_⟩
  rw [jet, jet, ← Category.assoc, ← Spec.map_comp, Category.assoc,
    ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
  rfl

private theorem denseChart [LocallyOfFiniteType p] [IsIntegral P] [Subsingleton T]
    (σ : Spec (.of k) ⟶ T) (hσ : σ ≫ t = 𝟙 _) {X : Scheme.{u}}
    (i : X ⟶ pullback p t) [IsOpenImmersion i] (W : X.Opens)
    (hne : (W : Set X).Nonempty) : IsSchemeTheoreticallyDominant W.ι := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  let g := i ≫ pullback.fst p t
  have inj : Function.Injective g := (fst_injective_of_section p t σ hσ).comp i.injective
  let V : P.Opens := ⟨g '' (W : Set X), g.isOpenMap _ W.isOpen⟩
  have back : g ⁻¹ᵁ V = W := by
    ext x
    change x ∈ g ⁻¹' (g '' (W : Set X)) ↔ x ∈ W
    rw [Set.preimage_image_eq _ inj]
    rfl
  have : IsDominant V.ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact V.isOpen.dense (hne.image g)
  have : IsSchemeTheoreticallyDominant V.ι := IsSchemeTheoreticallyDominant.of_isDominant _
  rw [← back]
  exact IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict g V)

/-- A rational left translation has a right inverse obtained by multiplying
the universal point by the inverse constant. Only one closed point of
the intersection needs to be chosen. -/
private theorem inChart [IsAlgClosed k] [LocallyOfFiniteType f] [IrreducibleSpace G]
    (L : RelativeGroupLaw k f) (V : G.Opens) [Nonempty (V : Scheme.{u})]
    (x : SchemeHomOver (𝟙 (Spec (.of k))) f) :
    ∃ v : SchemeHomOver (𝟙 (Spec (.of k))) f, v.val (fieldSpecPoint k) ∈ V ∧
      (L.mul _ x v).val (fieldSpecPoint k) ∈ V := by
  let c := GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) x
  let ψ := (L.mul f c (schemeHomOverId f)).val
  have eval {X : Scheme.{u}} {s : X ⟶ Spec (.of k)} (u : SchemeHomOver s f) :
      u.val ≫ ψ = (L.mul s (GoodReductionJacobian.schemeHomOverComp s
        (Category.comp_id s) x) u).val := by
    refine (congrArg Subtype.val (L.mul_natural f s u.val u.property c
      (schemeHomOverId f))).trans ?_
    apply L.mul_val_congr
    · change u.val ≫ f ≫ x.val = s ≫ x.val
      rw [← Category.assoc, u.property]
    · exact Category.comp_id _
  let v := L.mul f (L.inv f c) (schemeHomOverId f)
  have back : v.val ≫ ψ = 𝟙 _ := by
    rw [eval]
    change (L.mul f c (L.mul f (L.inv f c) (schemeHomOverId f))).val = _
    rw [← L.mul_assoc, L.mul_inv_cancel, L.one_mul, schemeHomOverId_coe]
  have ne : (V : Set G).Nonempty := by
    rw [← Scheme.Opens.range_ι V]
    exact Set.range_nonempty _
  have ne' : (ψ ⁻¹ᵁ V : Set G).Nonempty := by
    obtain ⟨z, hz⟩ := ne
    refine ⟨v.val z, ?_⟩
    change ψ (v.val z) ∈ V
    rwa [← Scheme.Hom.comp_apply, back]
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨z, hz, closed⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter V.isOpen (ψ ⁻¹ᵁ V).isOpen ne ne')
    (V ⊓ ψ ⁻¹ᵁ V).isOpen.isLocallyClosed
  let u : SchemeHomOver (𝟙 (Spec (.of k))) f :=
    ⟨pointOfClosedPoint f z closed, pointOfClosedPoint_comp f z closed⟩
  have hit : u.val (fieldSpecPoint k) = z := pointOfClosedPoint_apply f z closed _
  have value : u.val ≫ ψ = (L.mul _ x u).val :=
    (eval u).trans (L.mul_val_congr (Category.id_comp x.val) rfl)
  refine ⟨u, by rw [hit]; exact hz.1, ?_⟩
  rw [← value, Scheme.Hom.comp_apply, hit]
  exact hz.2

private theorem chartPair [IsAlgClosed k] [LocallyOfFiniteType f] [IrreducibleSpace G]
    [Subsingleton T] (L : RelativeGroupLaw k f) (V : G.Opens) [Nonempty (V : Scheme.{u})]
    (x : SchemeHomOver t f) (σ : Spec (.of k) ⟶ T) (hσ : σ ≫ t = 𝟙 _) :
    ∃ v w : SchemeHomOver t (V.ι ≫ f),
      NeronModelInfra.schemeHomOverComp w (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
        L.mul t x (NeronModelInfra.schemeHomOverComp v (⟨V.ι,
          rfl⟩ : SchemeHomOver (V.ι ≫ f) f)) := by
  let read := GoodReductionJacobian.schemeHomOverComp (f := f) σ hσ
  obtain ⟨v, hv, hw⟩ := inChart L V (read x)
  let u := GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) v
  have restrict : read u = v := by
    apply Subtype.ext
    change σ ≫ t ≫ v.val = v.val
    rw [← Category.assoc, hσ, Category.id_comp]
  have lift (z : SchemeHomOver t f) (h : (read z).val (fieldSpecPoint k) ∈ V) :
      ∃ w : SchemeHomOver t (V.ι ≫ f),
        NeronModelInfra.schemeHomOverComp w (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) = z := by
    have sub : Set.range z.val ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨b, rfl⟩
      rw [Subsingleton.elim b (σ (fieldSpecPoint k))]
      exact h
    exact ⟨⟨IsOpenImmersion.lift V.ι z.val sub, by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, z.property]⟩,
      Subtype.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  obtain ⟨a, ha⟩ := lift u (by rw [restrict]; exact hv)
  have prod : read (L.mul t x u) = L.mul _ (read x) v :=
    (L.mul_natural _ _ σ hσ x u).trans (congrArg (L.mul _ (read x)) restrict)
  obtain ⟨b, hb⟩ := lift (L.mul t x u) (by rw [prod]; exact hw)
  exact ⟨a, b, by rw [ha, hb]⟩

end

theorem _root_.GoodReductionJacobian.PartialAction.eq_one_of_forall_act_jet_eq_of_subsingleton
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace ↥G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι hι)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t]
    (x : SchemeHomOver t f)
    (hx : ∀ (n : ℕ)
      (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.val.base (fieldSpecPoint k)) ⧸
          IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.val.base (fieldSpecPoint k))) ^ n))
          ⟶ P),
      jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.val.base (fieldSpecPoint k))) ^ n))) ≫
        P.fromSpecStalk _ →
      ∃ hd : a.Defined
          (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
            SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
          (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
            SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
        (a.act _ _ hd).val = pullback.snd t (jn ≫ p) ≫ jn) :
    x = L.one t := by
  rcases isEmpty_or_nonempty ↥T with empty | nonempty
  · exact Subtype.ext ((isInitialOfIsEmpty (X := T)).hom_ext _ _)
  let b := Classical.choice nonempty
  have closed : IsClosed ({b} : Set T) := by
    rw [show ({b} : Set T) = Set.univ from Set.eq_univ_of_forall fun z => Subsingleton.elim z b]
    exact isClosed_univ
  let σ := pointOfClosedPoint t b closed
  have sec : σ ≫ t = 𝟙 _ := pointOfClosedPoint_comp t b closed
  -- Pull the action graph back to the parameter x. Both the jet tests
  -- and the model chart now map to the very same pullback.
  let h := pullback.lift (f := f) (g := p) (pullback.snd p t ≫ x.val) (pullback.fst p t)
    (by rw [Category.assoc, x.property]; exact pullback.condition.symm)
  let D : Scheme.{u} := pullback a.domain.ι h
  let i : D ⟶ pullback p t := pullback.snd a.domain.ι h
  let u : D ⟶ a.domain := pullback.fst a.domain.ι h
  let q := i ≫ pullback.fst p t
  let r := i ≫ pullback.snd p t
  let F := u ≫ a.hom
  have comm : u ≫ a.domain.ι = i ≫ h := pullback.condition
  have over : F ≫ p = q ≫ p := by
    unfold F q
    rw [Category.assoc, a.hom_comp, ← Category.assoc, comm, Category.assoc,
      ← Category.assoc h, pullback.lift_snd, Category.assoc]
  have base : q ≫ p = r ≫ t := by
    unfold q r
    rw [Category.assoc, pullback.condition, Category.assoc]
  have graph {Z : Scheme.{u}} (v : Z ⟶ T) (z : SchemeHomOver (v ≫ t) p)
      (hd : a.Defined (GoodReductionJacobian.schemeHomOverComp v rfl x) z) :
      ∃ d : Z ⟶ D, d ≫ q = z.val ∧ d ≫ r = v ∧ d ≫ F = (a.act _ _ hd).val := by
    let w := pullback.lift z.val v z.property
    have eq : a.liftDom _ _ hd ≫ a.domain.ι = w ≫ h := by
      rw [liftDom_ι]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
          pullback.lift_snd]
        rfl
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_fst]
    refine ⟨pullback.lift _ _ eq, ?_, ?_, ?_⟩
    · unfold q w; rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
    · unfold r w; rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
    · unfold F; rw [← Category.assoc, pullback.lift_fst, act_coe]
  let y := P₀.val (fieldSpecPoint k)
  have test (n : ℕ) :
      ∃ d : pullback t (jet y n ≫ p) ⟶ D,
        d ≫ q = pullback.snd t (jet y n ≫ p) ≫ jet y n ∧
        d ≫ r = pullback.fst t (jet y n ≫ p) ∧ d ≫ F = d ≫ q := by
    obtain ⟨hd, fixed⟩ := hx n (jet y n) rfl
    obtain ⟨d, l, m, val⟩ := graph (pullback.fst t (jet y n ≫ p))
      ⟨pullback.snd t (jet y n ≫ p) ≫ jet y n,
        (Category.assoc _ _ _).trans pullback.condition.symm⟩ hd
    exact ⟨d, l, m, val.trans (fixed.trans l.symm)⟩
  obtain ⟨origin, ho⟩ := jetOrigin P₀.val 1 one_ne_zero
  obtain ⟨d₁, l₁, -, -⟩ := test 1
  let w := pullback.lift (f := t) (g := jet y 1 ≫ p) σ origin
    (by rw [sec, ← Category.assoc, ho, P₀.property])
  let ξ := d₁ (w (fieldSpecPoint k))
  have center : q ξ = y := by
    unfold ξ y
    rw [← Scheme.Hom.comp_apply, l₁, ← Scheme.Hom.comp_apply, ← Category.assoc,
      pullback.lift_snd, ho]
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian (r ≫ t)
  have same : F = q := by
    refine eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq_of_isSchemeTheoreticallyDominant
      (denseChart σ sec i) F q p over ξ ?_
    intro n
    obtain ⟨g, hg⟩ := jetFactor q ξ y center n
    obtain ⟨δ, l, m, fixed⟩ := test n
    let aₙ := pullback.lift (f := t) (g := jet y n ≫ p) (jet ξ n ≫ r) g
      (by rw [Category.assoc, ← base, ← Category.assoc g, hg]; exact (Category.assoc _ _ _).symm)
    have fac : aₙ ≫ δ = jet ξ n := by
      rw [← cancel_mono i]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc (jet ξ n)]
        change (aₙ ≫ δ) ≫ q = jet ξ n ≫ q
        rw [Category.assoc, l, ← Category.assoc, pullback.lift_snd, hg]
      · rw [Category.assoc, Category.assoc (jet ξ n)]
        change (aₙ ≫ δ) ≫ r = jet ξ n ≫ r
        rw [Category.assoc, m, pullback.lift_fst]
    have equal : jet ξ n ≫ F = jet ξ n ≫ q := by
      rw [← fac, Category.assoc, fixed]
      exact (Category.assoc _ _ _).symm
    simpa only [jet, Category.assoc] using equal
  have : GeometricallyIrreducible f := geometricallyIrreducible L
  have : IrreducibleSpace G := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
  obtain ⟨v, w', val⟩ := chartPair L V x σ sec
  obtain ⟨hd, hw⟩ := hc t x v w' val
  let z := modelPoint ι hι v
  have eq : a.liftDom x z hd ≫ a.domain.ι =
      pullback.lift (f := p) (g := t) z.val (𝟙 T) (z.property.trans
        (Category.id_comp t).symm) ≫ h := by
    rw [liftDom_ι]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
        pullback.lift_snd, Category.id_comp]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_fst]
  have eq' : w' = v := by
    apply Subtype.ext
    rw [← cancel_mono ι]
    change (modelPoint ι hι w').val = z.val
    rw [← hw, act_coe]
    have res := (pullback.lift _ _ eq) ≫= same
    simpa only [F, q, i, u, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      pullback.lift_fst] using res
  subst w'
  let _ := L.pointGroup t
  let z' := NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)
  have cancel : x * z' = L.one t * z' := val.symm.trans (L.one_mul t z').symm
  exact mul_right_cancel cancel

end AbelianVarieties.NOSProofs.JetFaithfulness


namespace AbelianVarieties.NOSProofs.JetRepresentations

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory.Limits hiding pair
open GoodReductionJacobian.PartialAction
open AbelianVarieties.NOSProofs.InfinitesimalSections.AlgebraicGeometry.InfinitesimallyConstantH1
  (fst_injective_of_section subsingleton_primeSpectrum_quotient)
open AbelianVarieties.NOSProofs.JetFaithfulness
open TensorProduct
open scoped Matrix

universe u

noncomputable section

variable {k : Type u} [Field k] {G P : Scheme.{u}} {f : G ⟶ Spec (.of k)}
  {p : P ⟶ Spec (.of k)}

/-- Store all lower orders at once. Functoriality and multiplication
then follow from the homomorphism of groups of units. -/
def bundle {R : Type u} [CommRing R] {m : ℕ} (d : Fin m → ℕ) :
    (∀ i, GL (Fin (d i)) R) →* GL (Fin (∑ i, d i)) R :=
  let reindex := (Matrix.reindexAlgEquiv R R (finSigmaFinEquiv (n := d))).toRingEquiv
  let diag := Matrix.blockDiagonal'RingHom (fun i => Fin (d i)) R
  (Units.map (reindex.toRingHom.comp diag).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

theorem bundle_injective {R : Type u} [CommRing R] {m : ℕ} (d : Fin m → ℕ) :
    Function.Injective (bundle (R := R) d) := by
  intro x y e
  have blocks : Matrix.blockDiagonal' (fun i => (x i).val) =
      Matrix.blockDiagonal' (fun i => (y i).val) :=
    (Matrix.reindex (finSigmaFinEquiv (n := d)) (finSigmaFinEquiv (n := d))).injective
      (congrArg Units.val e)
  exact funext fun i => Units.ext (congrFun (Matrix.blockDiagonal'_injective blocks) i)

theorem bundle_natural {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (d : Fin m → ℕ) (φ : R →+* S) (x : ∀ i, GL (Fin (d i)) R) :
    bundle d (fun i => Matrix.GeneralLinearGroup.map φ (x i)) =
      Matrix.GeneralLinearGroup.map φ (bundle d x) := by
  apply Units.ext
  ext i j
  have e := Matrix.blockDiagonal'_map (fun a => (x a).val) φ (map_zero φ)
  let r := (finSigmaFinEquiv (n := d)).symm
  exact (congrFun (congrFun e (r i)) (r j)).symm

/-- Coordinate expansion after arbitrary quasi-compact quasi-separated
base change, using the canonical tensor equivalence of global sections. -/
private theorem expansion {Y : Scheme.{u}} (y : Y ⟶ Spec (.of k))
    [CompactSpace Y] [QuasiSeparatedSpace Y] {A : Type u} [CommRing A] [Algebra k A]
    {d : ℕ} (b : Module.Basis (Fin d) k A) (s : Spec (.of A) ⟶ Spec (.of k))
    (hs : s = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    Function.Bijective (fun c : Fin d → Γ(Y, ⊤) => ∑ i,
      (pullback.fst y s).appTop.hom (c i) *
        (pullback.snd y s).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom (b i))) := by
  subst s
  let : Algebra A Γ(pullback y (Spec.map (CommRingCat.ofHom (algebraMap k A))), ⊤) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop).hom.toAlgebra
  let B : Type u := Γ(Y, ⊤)
  let _ : Algebra k B := ((Scheme.ΓSpecIso (.of k)).inv ≫ y.appTop).hom.toAlgebra
  let e := specPullbackSectionsTensorEquiv (A := A) y
  let swap := Algebra.TensorProduct.comm k B A
  let basis := Algebra.TensorProduct.basis B b
  convert e.bijective.comp (swap.bijective.comp basis.equivFun.symm.bijective) using 1
  funext c
  symm
  simp only [Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have term : swap (c i • basis i) = ((1 : A) ⊗ₜ[k] c i) * (b i ⊗ₜ[k] (1 : B)) := by
    simp only [basis, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  rw [term, map_mul]
  exact congrArg₂ (· * ·) (specPullbackSectionsTensorEquiv_one_tmul (A := A) y (c i))
    (e.commutes (b i))

private theorem app {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) (s : Γ(Z, ⊤)) :
    (g ≫ h).appTop.hom s = g.appTop.hom (h.appTop.hom s) := by
  rw [Scheme.Hom.comp_appTop]
  rfl

private theorem representationOfFiniteJet {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (A : Type u) [CommRing A] [Algebra k A] (dA : ℕ) (b : Module.Basis (Fin dA) k A)
    (sA : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k))
    (hsA : sA = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (jA : Spec (CommRingCat.of A) ⟶ P) [Mono jA] (hjs : jA ≫ p = sA)
    (β : pullback f sA ⟶ Spec (CommRingCat.of A))
    (hβs : β ≫ sA = pullback.fst f sA ≫ f)
    (action : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (γ : SchemeHomOver t f)
      (z : T ⟶ Spec (.of A)) (hz : z ≫ sA = t),
      ∃ hd : a.Defined γ ⟨z ≫ jA, by rw [Category.assoc, hjs, hz]⟩,
        (a.act γ ⟨z ≫ jA, by rw [Category.assoc, hjs, hz]⟩ hd).val =
          (pullback.lift γ.val z (γ.property.trans hz.symm) ≫ β) ≫ jA)
    : ∃ (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
        SchemeHomOver t f → GL (Fin dA) Γ(T, ⊤)),
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        ρ t (L.mul t x y) = ρ t x * ρ t y) ∧
      (∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
        (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
        (x : SchemeHomOver t f),
        ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
          Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x)) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        ρ t x = 1 →
        ∃ hd : a.Defined
            (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jA ≫ p)) rfl x :
              SchemeHomOver (pullback.fst t (jA ≫ p) ≫ t) f)
            (⟨pullback.snd t (jA ≫ p) ≫ jA, by rw [Category.assoc, pullback.condition]⟩ :
              SchemeHomOver (pullback.fst t (jA ≫ p) ≫ t) p),
          (a.act _ _ hd).val = pullback.snd t (jA ≫ p) ≫ jA) := by
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace G := quasiSeparatedSpace_of_quasiSeparated f
  let b₀ (i : Fin dA) := (Scheme.ΓSpecIso (.of A)).inv.hom (b i)
  let coord := Equiv.ofBijective _ (expansion f b sA hsA)
  -- Use row coefficients, so a left action gives matrices in multiplication order.
  let C : Matrix (Fin dA) (Fin dA) Γ(G, ⊤) := fun i => coord.symm (β.appTop.hom (b₀ i))
  let M {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x : SchemeHomOver t f) :=
    x.val.appTop.hom.mapMatrix C
  let vector {T : Scheme.{u}} (v : T ⟶ Spec (.of A)) (i : Fin dA) := v.appTop.hom (b₀ i)
  let step {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x : SchemeHomOver t f)
      (v : SchemeHomOver t sA) : SchemeHomOver t sA :=
    ⟨pair x v ≫ β, by rw [Category.assoc, hβs, pullback.lift_fst_assoc, x.property]⟩
  let embed {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (v : SchemeHomOver t sA) :
      SchemeHomOver t p := ⟨v.val ≫ jA, by rw [Category.assoc, hjs, v.property]⟩
  have eval {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x : SchemeHomOver t f)
      (v : SchemeHomOver t sA) :
      vector (step x v).val = M x *ᵥ vector v.val := by
    funext i
    have row : β.appTop.hom (b₀ i) = ∑ j, (pullback.fst f sA).appTop.hom (C i j) *
        (pullback.snd f sA).appTop.hom (b₀ j) :=
      (coord.apply_symm_apply _).symm
    change (pair x v ≫ β).appTop.hom (b₀ i) =
      ∑ j, x.val.appTop.hom (C i j) * v.val.appTop.hom (b₀ j)
    rw [app, row, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← app, ← app, pullback.lift_fst, pullback.lift_snd]
  have acts {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x : SchemeHomOver t f)
      (v : SchemeHomOver t sA) :
      ∃ h : a.Defined x (embed v), a.act x (embed v) h = embed (step x v) := by
    obtain ⟨hd, he⟩ := action x v.val v.property
    exact ⟨hd, Subtype.ext he⟩
  have inj {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} : Function.Injective (embed (t := t)) := by
    intro u v e
    exact Subtype.ext ((cancel_mono jA).mp (congrArg Subtype.val e))
  have comp {T : Scheme.{u}} {t : T ⟶ Spec (.of k)}
      (x y : SchemeHomOver t f) (v : SchemeHomOver t sA) :
      step (L.mul t x y) v = step x (step y v) := by
    obtain ⟨d, e⟩ := acts y v
    obtain ⟨d', e'⟩ := acts x (step y v)
    have d'' : a.Defined x (a.act y (embed v) d) := e.symm ▸ d'
    obtain ⟨h, he⟩ := ha t x y _ d d''
    apply inj
    exact (acts (L.mul t x y) v).choose_spec.symm.trans
      (he.symm.trans ((a.act_congr rfl e d'' d').trans e'))
  have natural {T Z : Scheme.{u}} {t : T ⟶ Spec (.of k)} {s : Z ⟶ Spec (.of k)}
      (u : Z ⟶ T) (h : u ≫ t = s) (x : SchemeHomOver t f) :
      u.appTop.hom.mapMatrix (M x) = M (GoodReductionJacobian.schemeHomOverComp u h x) := by
    ext i j
    exact (app u x.val (C i j)).symm
  -- A matrix over a test scheme is determined by the universal jet vector.
  have unique {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) [CompactSpace T] [QuasiSeparatedSpace T]
      (B D : Matrix (Fin dA) (Fin dA) Γ(T, ⊤))
      (h : (pullback.fst t sA).appTop.hom.mapMatrix B *ᵥ vector (pullback.snd t sA) =
        (pullback.fst t sA).appTop.hom.mapMatrix D *ᵥ vector (pullback.snd t sA)) : B = D := by
    ext i j
    have row : B i = D i := (expansion t b sA hsA).1 (congrFun h i)
    exact congrFun row j
  have mulQC {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) [CompactSpace T] [QuasiSeparatedSpace T]
      (x y : SchemeHomOver t f) : M (L.mul t x y) = M x * M y := by
    apply unique t
    let v : SchemeHomOver (pullback.fst t sA ≫ t) sA := ⟨pullback.snd t sA, pullback.condition.symm⟩
    change _ *ᵥ vector v.val = _ *ᵥ vector v.val
    rw [map_mul, natural _ rfl, natural _ rfl, natural _ rfl, L.mul_natural,
      ← Matrix.mulVec_mulVec, ← eval, comp, eval, eval]
  have mul {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x y : SchemeHomOver t f) :
      M (L.mul t x y) = M x * M y := by
    let q := pullback.fst f f ≫ f
    have : CompactSpace ↥(pullback f f) := QuasiCompact.compactSpace_of_compactSpace q
    have : QuasiSeparatedSpace ↥(pullback f f) := quasiSeparatedSpace_of_quasiSeparated q
    let l : SchemeHomOver q f := ⟨pullback.fst f f, rfl⟩
    let r : SchemeHomOver q f := ⟨pullback.snd f f, pullback.condition.symm⟩
    have base : pair x y ≫ q = t := by unfold q; rw [pullback.lift_fst_assoc, x.property]
    have eq := congrArg (pair x y).appTop.hom.mapMatrix (mulQC q l r)
    rw [map_mul, natural _ base, natural _ base, natural _ base, L.mul_natural,
      show GoodReductionJacobian.schemeHomOverComp (pair x y) base l = x from
        Subtype.ext (pullback.lift_fst _ _ _),
      show GoodReductionJacobian.schemeHomOverComp (pair x y) base r = y from
        Subtype.ext (pullback.lift_snd _ _ _)] at eq
    exact eq
  have one {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) : M (L.one t) = 1 := by
    let id := 𝟙 (Spec (.of k))
    have source : M (L.one id) = 1 := by
      let v : SchemeHomOver (pullback.fst id sA ≫ id) sA :=
        ⟨pullback.snd id sA, pullback.condition.symm⟩
      obtain ⟨d, e⟩ := acts (L.one _) v
      have fixed : step (L.one _) v = v := inj (e.symm.trans (hu _ _ d))
      apply unique id
      change _ *ᵥ vector v.val = _ *ᵥ vector v.val
      rw [natural _ rfl, L.one_natural, map_one, Matrix.one_mulVec, ← eval, fixed]
    rw [← L.one_natural id t t (Category.comp_id t), ← natural, source, map_one]
  let rep {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) :=
    let _ := L.pointGroup t
    (show SchemeHomOver t f →* Matrix (Fin dA) (Fin dA) Γ(T, ⊤) from
      { toFun := M, map_one' := one t, map_mul' := mul t }).toHomUnits
  refine ⟨fun t x => rep t x, ?_, ?_, ?_⟩
  · intro T t x y
    exact Units.ext (mul t x y)
  · intro T T' t t' ψ hψ x
    exact Units.ext (natural ψ hψ x).symm
  intro T t x h
  have triv : M x = 1 := congrArg Units.val h
  let u := pullback.fst t (jA ≫ p)
  let v : SchemeHomOver (u ≫ t) sA := ⟨pullback.snd t (jA ≫ p), by
    exact ((pullback.snd t (jA ≫ p) ≫= hjs.symm).trans pullback.condition.symm)⟩
  let z := GoodReductionJacobian.schemeHomOverComp u rfl x
  obtain ⟨hd, act⟩ := acts z v
  have fixed : vector (step z v).val = vector v.val := by
    rw [eval, show M z = 1 by unfold z; rw [← natural, triv, map_one], Matrix.one_mulVec]
  -- The basis generates every global section of the finite affine scheme.
  have same : (step z v).val = v.val := by
    apply ext_of_isAffine
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    let a₀ := (Scheme.ΓSpecIso (.of A)).hom.hom s
    have repr : s = (Scheme.ΓSpecIso (.of A)).inv.hom (∑ i, b.repr a₀ i • b i) := by
      rw [b.sum_repr]
      change s = ((Scheme.ΓSpecIso (.of A)).hom ≫ (Scheme.ΓSpecIso (.of A)).inv).hom s
      rw [Iso.hom_inv_id]
      rfl
    rw [repr, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hscalar (c : k) : (Scheme.ΓSpecIso (.of A)).inv.hom (algebraMap k A c) =
        sA.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) := by
      rw [hsA]
      have nat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))
      exact congr($(nat).hom c)
    rw [Algebra.smul_def, map_mul, hscalar, map_mul, map_mul, ← app, ← app,
      (step z v).property, v.property]
    exact congrArg (fun entry => (u ≫ t).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom
      (b.repr a₀ i)) * entry) (congrFun fixed i)
  refine ⟨hd, ?_⟩
  exact (congrArg Subtype.val act).trans (congrArg (fun m => m ≫ jA) same)

private theorem actionOnPointJet {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    (a : PartialAction k f p)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hall : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀)
    (n : ℕ) :
    let O : CommRingCat.{u} := P.presheaf.stalk (P₀.val.base (fieldSpecPoint k))
    let A : Type u := O ⧸ IsLocalRing.maximalIdeal O ^ n
    ∀ (sA : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k))
      (jA : Spec (CommRingCat.of A) ⟶ P)
      (_ : jA = Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫ P.fromSpecStalk _)
      (σ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
      (_ : σ ≫ sA = 𝟙 _) (_ : σ ≫ jA = P₀.val) (hjs : jA ≫ p = sA),
      ∃ β : pullback f sA ⟶ Spec (CommRingCat.of A),
        β ≫ sA = pullback.fst f sA ≫ f ∧
        ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
          (βT : T ⟶ Spec (CommRingCat.of A)) (hβT : βT ≫ sA = t),
          ∃ hd : a.Defined γ
              ⟨βT ≫ jA, by rw [Category.assoc, hjs, hβT]⟩,
            (a.act γ ⟨βT ≫ jA, by rw [Category.assoc, hjs, hβT]⟩ hd).val =
              (pullback.lift γ.val βT (γ.property.trans hβT.symm) ≫ β) ≫ jA := by
  intro O A sA jA hjA σ hσs hσj hjs
  have : Subsingleton ↥(Spec (.of A)) := subsingleton_primeSpectrum_quotient O n
  let t := pullback.fst f sA ≫ f
  let x : SchemeHomOver t f := ⟨pullback.fst f sA, rfl⟩
  let z : SchemeHomOver t p :=
    ⟨pullback.snd f sA ≫ jA, by rw [Category.assoc, hjs]; exact pullback.condition.symm⟩
  let e := pair (schemeHomOverId f) (GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f)
    (⟨σ, hσs⟩ : SchemeHomOver (𝟙 _) sA))
  have l : e ≫ pullback.fst f sA = 𝟙 G := pullback.lift_fst _ _ _
  have r : e ≫ pullback.snd f sA = f ≫ σ := pullback.lift_snd _ _ _
  have base : e ≫ t = f := by unfold t; rw [← Category.assoc, l, Category.id_comp]
  let γ := GoodReductionJacobian.schemeHomOverComp e base x
  let y := GoodReductionJacobian.schemeHomOverComp e base z
  have eq : y = GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) P₀ := by
    apply Subtype.ext
    change e ≫ pullback.snd f sA ≫ jA = f ≫ P₀.val
    rw [← Category.assoc, r, Category.assoc, hσj]
  have fixed : ∃ d : a.Defined γ y, a.act γ y d = y := by
    rw [eq]
    exact hall f γ
  obtain ⟨d, fix⟩ := fixed
  have surj : Function.Surjective e := by
    intro w
    refine ⟨pullback.fst f sA w, fst_injective_of_section f sA σ hσs ?_⟩
    rw [← Scheme.Hom.comp_apply, l]
    rfl
  have defined : a.Defined x z := by
    intro w hw
    obtain ⟨v, rfl⟩ := hw
    obtain ⟨b, rfl⟩ := surj v
    apply d
    exact ⟨b, by unfold γ y; rw [pair_precomp, Scheme.Hom.comp_apply]⟩
  have origin : e ≫ (a.act x z defined).val = f ≫ P₀.val :=
    congrArg Subtype.val ((a.act_comp e base x z defined d).symm.trans (fix.trans eq))
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace G := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨β, fac⟩ := exists_comp_specMap_quotient_maximalIdeal_pow_eq_of_section_comp_eq
    p P₀.val P₀.property n jA hjA sA hjs σ hσj f e l r (a.act x z defined).val origin
  refine ⟨β, ?_, ?_⟩
  · exact (β ≫= hjs.symm).trans ((Category.assoc _ _ _).symm.trans
      ((fac =≫ p).trans (a.act x z defined).property))
  intro T s g v hv
  let w := pullback.lift g.val v (g.property.trans hv.symm)
  have over : w ≫ t = s := by unfold t; rw [pullback.lift_fst_assoc, g.property]
  have gx : GoodReductionJacobian.schemeHomOverComp w over x = g :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have vz : GoodReductionJacobian.schemeHomOverComp w over z =
      (⟨v ≫ jA, by rw [Category.assoc, hjs, hv]⟩ : SchemeHomOver s p) :=
    Subtype.ext (pullback.lift_snd_assoc _ _ _ _)
  have hd := a.defined_comp w over x z defined
  have hd' := hd
  rw [gx, vz] at hd'
  refine ⟨hd', ?_⟩
  rw [← a.act_congr gx vz hd hd', a.act_comp w over x z defined,
    GoodReductionJacobian.schemeHomOverComp_coe, ← fac]
  exact (Category.assoc w β jA).symm

theorem eachOrder {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hall : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀)
    (n : ℕ) :
    ∃ (d : ℕ) (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
        SchemeHomOver t f → GL (Fin d) Γ(T, ⊤)),
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        ρ t (L.mul t x y) = ρ t x * ρ t y) ∧
      (∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
        (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
        (x : SchemeHomOver t f),
        ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
          Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x)) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
        (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.val.base (fieldSpecPoint k)) ⧸
            IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.val.base
                (fieldSpecPoint k))) ^ n))
            ⟶ P),
        jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.val.base (fieldSpecPoint k))) ^ n))) ≫
        P.fromSpecStalk _ →
        ρ t x = 1 →
        ∃ hd : a.Defined
            (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
            (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
          (a.act _ _ hd).val = pullback.snd t (jn ≫ p) ≫ jn) := by
  let z := P₀.val (fieldSpecPoint k)
  let O : CommRingCat.{u} := P.presheaf.stalk z
  let I := IsLocalRing.maximalIdeal O ^ n
  let A : Type u := O ⧸ I
  by_cases hn : n = 0
  · have : Subsingleton A := Ideal.Quotient.subsingleton_iff.mpr
      (by unfold I; rw [hn, pow_zero, Ideal.one_eq_top])
    refine ⟨1, fun _ _ => 1, ?_, ?_, ?_⟩
    · intros
      exact (one_mul _).symm
    · intros
      exact (map_one _).symm
    · intro T t x j hj _
      have empty : IsEmpty (PrimeSpectrum A) := inferInstance
      have : IsEmpty ↥(pullback t (j ≫ p)) := @Function.isEmpty _ _ empty (pullback.snd t (j ≫ p))
      exact ⟨fun _ h => h.elim fun v _ => isEmptyElim v,
        (isInitialOfIsEmpty (X := pullback t (j ≫ p))).hom_ext _ _⟩
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  let _ : Algebra k O := stalkAlgebra p z
  let aug : O →ₐ[k] k := Scheme.rationalPointStalkAlgHom p P₀.val P₀.property
  have : IsLocalHom (algebraMap k O) := by
    refine ⟨fun c h => ?_⟩
    simpa only [AlgHom.commutes, Algebra.algebraMap_self_apply] using h.map aug
  have onto : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap k O)) := by
    intro x
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨IsLocalRing.residue k (aug o), ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    change IsLocalRing.residue O (algebraMap k O (aug o)) = IsLocalRing.residue O o
    erw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ← Scheme.rationalPointStalkAlgHom_ker p P₀.val P₀.property]
    change aug (algebraMap k O (aug o) - o) = 0
    rw [map_sub, aug.commutes, Algebra.algebraMap_self_apply, sub_self]
  have : Module.Finite k A :=
    IsLocalRing.moduleFinite_quotient_maximalIdeal_pow_of_residueField_map_surjective onto n
  let j : Spec (.of A) ⟶ P := jet z n
  let s := j ≫ p
  have hs : s = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    unfold s j jet
    rw [Category.assoc, fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra,
      ← Spec.map_comp]
    rfl
  have : Mono j := by
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    unfold j jet
    infer_instance
  obtain ⟨σ, hσ⟩ := jetOrigin P₀.val n hn
  have origin : σ ≫ s = 𝟙 _ := (Category.assoc _ _ _).symm.trans
    ((hσ =≫ p).trans P₀.property)
  obtain ⟨β, base, action⟩ := actionOnPointJet f p a P₀ hall n s j rfl σ origin hσ rfl
  obtain ⟨ρ, mul, nat, detect⟩ := representationOfFiniteJet f L p a hu ha A
    (Module.finrank k A) (Module.finBasis k A) s hs j rfl β base action
  refine ⟨_, ρ, mul, nat, ?_⟩
  intro T t x j' hj' h
  subst j'
  exact detect t x h

end
end AbelianVarieties.NOSProofs.JetRepresentations

namespace GoodReductionJacobian.PartialAction

open CategoryTheory AlgebraicGeometry NeronModelInfra
open CategoryTheory.Limits hiding pair
open AbelianVarieties.NOSProofs.JetRepresentations

universe u

theorem exists_generalLinearGroup_jet_of_forall_defined_act_eq
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hall : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) :
    ∃ (d : ℕ → ℕ)
      (ρ : ∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
        SchemeHomOver t f → GL (Fin (d n)) Γ(T, ⊤)),
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        ρ n t (L.mul t x y) = ρ n t x * ρ n t y) ∧
      (∀ (n : ℕ) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
        (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
        (x : SchemeHomOver t f),
        ρ n t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
          Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ n t x)) ∧
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        ρ (n + 1) t x = 1 → ρ n t x = 1) ∧
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
        (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.val.base (fieldSpecPoint k)) ⧸
            IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.val.base
                (fieldSpecPoint k))) ^ n))
            ⟶ P),
        jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.val.base (fieldSpecPoint k))) ^ n))) ≫
        P.fromSpecStalk _ →
        ρ n t x = 1 →
        ∃ hd : a.Defined
            (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
            (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
          (a.act _ _ hd).val = pullback.snd t (jn ≫ p) ≫ jn) := by
  choose dim mat mul nat detect using fun n => eachOrder f L p a hu ha P₀ hall n
  let size (n : ℕ) (i : Fin (n + 1)) := dim i.val
  let family (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : SchemeHomOver t f)
      (i : Fin (n + 1)) := mat i.val t x
  have kernel (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : SchemeHomOver t f)
      (h : bundle (size n) (family n t x) = 1) : family n t x = 1 :=
    bundle_injective (size n) (h.trans (map_one _).symm)
  refine ⟨fun n => ∑ i, size n i, fun n {_} t x => bundle (size n) (family n t x), ?_, ?_, ?_, ?_⟩
  · intro n T t x y
    rw [← map_mul]
    exact congrArg (bundle (size n)) (funext fun i => mul i.val t x y)
  · intro n T T' t t' ψ hψ x
    rw [← bundle_natural]
    exact congrArg (bundle (size n)) (funext fun i => nat i.val t t' ψ hψ x)
  · intro n T t x h
    have vanishes : family n t x = 1 :=
      funext fun i => congrFun (kernel _ t x h) (Fin.castSucc i)
    exact (congrArg (bundle (size n)) vanishes).trans (map_one _)
  · intro n T t x j hj h
    exact detect n t x j hj (congrFun (kernel n t x h) (Fin.last n))

end GoodReductionJacobian.PartialAction
