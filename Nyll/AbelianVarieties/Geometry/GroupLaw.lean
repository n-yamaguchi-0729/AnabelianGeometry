/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Translation
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

import StacksFrontier.AlgebraicGeometry.GroupScheme.UnramifiedTranslation
import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Relative group laws, translations and kernels

Construct translation and shear isomorphisms and compare relative kernels and torsor products.
-/

@[expose] public section

section

namespace AbelianVarieties.NOSProofs.TranslationAutomorphisms


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace Translations

variable {k : Type u} [CommRing k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L :
    RelativeGroupLaw k f)

/-- The constant relative point induced by a point over the base. -/
def const (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T : Scheme.{u}} (t : T ⟶ Spec
    (CommRingCat.of k)) :
    SchemeHomOver t f :=
  schemeHomOverComp t (Category.comp_id t) a

theorem comp_rt (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (P : SchemeHomOver t f) :
    P.val ≫ L.translate a = (L.mul t P (const a t)).val := by
  have hid : GoodReductionJacobian.schemeHomOverComp P.val P.property
    (NeronModelInfra.schemeHomOverId f) = P :=
    NeronModelInfra.schemeHomOverComp_id_right P
  have hc : GoodReductionJacobian.schemeHomOverComp P.val P.property (const a f) = const a t := by
    apply Subtype.ext
    change P.val ≫ f ≫ a.val = t ≫ a.val
    rw [← Category.assoc, P.property]
  have h := L.mul_natural f t P.val P.property (NeronModelInfra.schemeHomOverId f) (const a f)
  rw [hid, hc] at h
  exact congrArg Subtype.val h

theorem rt_mul (a b : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    L.translate a ≫ L.translate b = L.translate (L.mul (𝟙 _) a b) := by
  let x := L.mul f (NeronModelInfra.schemeHomOverId f) (const a f)
  have h : L.mul f x (const b f) =
      L.mul f (NeronModelInfra.schemeHomOverId f) (const (L.mul (𝟙 _) a b) f) :=
    (L.mul_assoc f (NeronModelInfra.schemeHomOverId f) (const a f) (const b f)).trans
      (congrArg (L.mul f (NeronModelInfra.schemeHomOverId f))
        (L.mul_natural (𝟙 _) f f (Category.comp_id f) a b).symm)
  exact (comp_rt L b f x).trans (congrArg Subtype.val h)

/-- The inverse shift is the shift by the inverse section. -/
def rtIso (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G ≅ G where
  hom := L.translate a
  inv := L.translate (L.inv (𝟙 _) a)
  hom_inv_id := by rw [rt_mul, L.mul_inv_cancel, L.translate_one]
  inv_hom_id := by rw [rt_mul, L.inv_mul_cancel, L.translate_one]

scoped instance (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : IsIso (L.translate a) :=
  (rtIso L a).isIso_hom

end Translations

end

theorem _root_.GoodReductionJacobian.RelativeGroupLaw.exists_iso_hom_comp_eq_one_comp_eq
    {R : Type u} [CommRing R] {X : Scheme.{u}} {g : X ⟶ Spec (CommRingCat.of R)} (L :
      RelativeGroupLaw R g)
    (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) g) :
    ∃ τ : X ≅ X, τ.hom ≫ g = g ∧ (L.one (𝟙 (Spec (CommRingCat.of R)))).val ≫ τ.hom = a.val := by
  refine ⟨Translations.rtIso L a, L.translate_over a, ?_⟩
  exact (Translations.comp_rt L a (𝟙 _) (L.one (𝟙 _))).trans
    ((congrArg Subtype.val (L.one_mul _ (Translations.const a (𝟙 _)))).trans
      (Category.id_comp a.val))

end AbelianVarieties.NOSProofs.TranslationAutomorphisms
end

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

universe u

/-- Multiplication together with the first projection exhibits the fibre product of a group
scheme with itself. -/
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.isPullback_mul_fst
    {R : Type u} [CommRing R] {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
    (LG : RelativeGroupLaw R g) :
    IsPullback
      (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g,
        pullback.condition.symm⟩).val
      (pullback.fst g g) g g := by
  let X := Over.mk g
  let : GrpObj X := LG.grpObjOverMk
  let p := fst X X
  let q := snd X X
  have : IsIso (AlgebraicGeometry.grpShear (G := X)) := AlgebraicGeometry.isIso_grpShear
  let e := asIso (AlgebraicGeometry.grpShear (G := X)) ≪≫ β_ X X
  let a : SchemeHomOver (pullback.fst g g ≫ g) g := ⟨pullback.fst g g, rfl⟩
  let b : SchemeHomOver (pullback.fst g g ≫ g) g := ⟨pullback.snd g g, pullback.condition.symm⟩
  refine IsPullback.of_iso_pullback ⟨(LG.mul _ a b).property⟩
    ((Over.forget (Spec (CommRingCat.of R))).mapIso e) ?_ ?_
  · change ((lift p (p * q) ≫ (β_ X X).hom) ≫ p).left = _
    rw [Category.assoc, braiding_hom_fst, lift_snd]
    exact congrArg Subtype.val (LG.overHomEquivSchemeHomOver_mul (X ⊗ X) p q)
  · change ((lift p (p * q) ≫ (β_ X X).hom) ≫ q).left = _
    rw [Category.assoc, braiding_hom_snd, lift_fst]; rfl

end

section


open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

universe u

/-- Left translation by a relative point acts as an automorphism on the corresponding product. -/
theorem
    _root_.GoodReductionJacobian.RelativeGroupLaw.exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul
    {R : Type u} [CommRing R] {G T : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R g) (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t g) :
    ∃ σ : pullback t g ≅ pullback t g,
      σ.hom ≫ pullback.fst t g = pullback.fst t g ∧
      σ.hom ≫ pullback.snd t g =
        (L.mul (pullback.fst t g ≫ t) ⟨pullback.fst t g ≫ a.val, by rw [Category.assoc, a.property]⟩
          ⟨pullback.snd t g, pullback.condition.symm⟩).val := by
  let X := Over.mk t
  let Y := Over.mk g
  let : GrpObj Y := L.grpObjOverMk
  let b : X ⟶ Y := Over.homMk a.val a.property
  let p := fst X Y
  let q := snd X Y
  have : IsIso (AlgebraicGeometry.grpHomShear b) := AlgebraicGeometry.isIso_grpHomShear b
  refine ⟨(Over.forget (Spec (CommRingCat.of R))).mapIso
    (asIso (AlgebraicGeometry.grpHomShear b)), ?_, ?_⟩
  · change (lift p ((p ≫ b) * q) ≫ p).left = pullback.fst t g
    exact congrArg Over.Hom.left (lift_fst p ((p ≫ b) * q))
  · change (lift p ((p ≫ b) * q) ≫ q).left = _
    rw [lift_snd]
    exact congrArg Subtype.val (L.overHomEquivSchemeHomOver_mul (X ⊗ Y) (p ≫ b) q)

end

section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AbelianVarieties.NOSProofs.TranslationAutomorphisms.Translations

universe u

/-- Right translation and its inverse realize multiplication by the point and its inverse on
every test scheme. -/
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.exists_iso_hom_comp_eq_and_comp_hom_eq_mul
    (R : Type u) [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : GoodReductionJacobian.RelativeGroupLaw R f)
    (d : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    ∃ τ : A ≅ A, τ.hom ≫ f = f ∧ τ.inv ≫ f = f ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : NeronModelInfra.SchemeHomOver t f),
        x.val ≫ τ.hom = (L.mul t x (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t)
          d)).val) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : NeronModelInfra.SchemeHomOver t f),
        x.val ≫ τ.inv = (L.mul t x (L.inv t (GoodReductionJacobian.schemeHomOverComp t
          (Category.comp_id t) d))).val) := by
  refine ⟨rtIso L d, L.translate_over d, L.translate_over (L.inv (𝟙 _) d),
    fun t x => comp_rt L d t x, ?_⟩
  intro T t x
  exact (comp_rt L (L.inv (𝟙 _) d) t x).trans
    (congrArg (fun y => (L.mul t x y).val) (L.inv_natural (𝟙 _) t t (Category.comp_id t) d))

end

section

namespace AbelianVarieties.NOSProofs.KernelTorsor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

/-- Translation by a represented identity kernel exhibits the literal action square
as a pullback. The multiplication order is the kernel element followed by the group point. -/
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.isPullback_action_of_comp_eq_one_iff
    (k : Type u) [CommRing k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [Mono i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) :
    IsPullback (L.action i) (pullback.snd (i ≫ f) f) q.val q.val := by
  let S := Spec (CommRingCat.of k)
  let U := Over.mk (i ≫ f)
  let X := Over.mk f
  let Y := Over.mk fQ
  let : GrpObj X := L.grpObjOverMk
  let : GrpObj Y := LQ.grpObjOverMk
  let j : U ⟶ X := Over.homMk i rfl
  let p : X ⟶ Y := Over.homMk q.val q.property
  have : Mono j := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono i))
  let onPoints (T : Over S) : (T ⟶ X) →* (T ⟶ Y) :=
    MonoidHom.mk' (fun x => x ≫ p) fun x y => by
      apply (overHomEquivSchemeHomOver T fQ).injective
      rw [LQ.overHomEquivSchemeHomOver_mul]
      change NeronModelInfra.schemeHomOverComp (overHomEquivSchemeHomOver T f (x * y)) q = _
      rw [L.overHomEquivSchemeHomOver_mul]
      exact hq T.hom _ _
  have hkernel (T : Over S) (x : T ⟶ X) :
      onPoints T x = 1 ↔ ∃ z : T ⟶ U, z ≫ j = x := by
    let ex := overHomEquivSchemeHomOver T f
    let eu := overHomEquivSchemeHomOver T (i ≫ f)
    constructor
    · intro hx
      have hx' := congrArg (overHomEquivSchemeHomOver T fQ) hx
      rw [LQ.overHomEquivSchemeHomOver_one] at hx'
      change NeronModelInfra.schemeHomOverComp (ex x) q = LQ.one T.hom at hx'
      obtain ⟨z, hz⟩ := (hker T.hom (ex x)).mp hx'
      exact ⟨eu.symm z, ex.injective hz⟩
    · rintro ⟨z, hz⟩
      apply (overHomEquivSchemeHomOver T fQ).injective
      rw [LQ.overHomEquivSchemeHomOver_one]
      exact (hker T.hom (ex x)).mpr ⟨eu z, congrArg ex hz⟩
  let a : U ⊗ X ⟶ X := (fst U X ≫ j) * snd U X
  have hsq : a ≫ p = snd U X ≫ p := by
    change onPoints (U ⊗ X) ((fst U X ≫ j) * snd U X) = onPoints (U ⊗ X) (snd U X)
    rw [map_mul, (hkernel _ _).mpr ⟨fst U X, rfl⟩, one_mul]
  have hp : IsPullback a (snd U X) p p := by
    refine ⟨⟨hsq⟩, ⟨?_⟩⟩
    change IsLimit (PullbackCone.mk a (snd U X) hsq)
    apply PullbackCone.isLimitAux'
    intro c
    have hqxy : onPoints c.pt c.fst = onPoints c.pt c.snd := c.condition
    have hdiff : onPoints c.pt (c.fst * c.snd⁻¹) = 1 := by
      rw [map_mul, map_inv, hqxy, mul_inv_cancel]
    choose z hz using (hkernel c.pt _).mp hdiff
    refine ⟨lift z c.snd, ?_, lift_snd _ _, ?_⟩
    · change lift z c.snd ≫ ((fst U X ≫ j) * snd U X) = c.fst
      rw [MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd, hz, inv_mul_cancel_right]
    · intro w hw hwb
      change w ≫ snd U X = c.snd at hwb
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, ← cancel_mono j, hz]
        change w ≫ ((fst U X ≫ j) * snd U X) = c.fst at hw
        rw [MonObj.comp_mul, ← Category.assoc, hwb] at hw
        exact eq_mul_inv_of_mul_eq hw
      · exact hwb.trans (lift_snd _ _).symm
  have haction : a.left = L.action i := by
    let T := U ⊗ X
    let x : T ⟶ X := fst U X ≫ j
    let y : T ⟶ X := snd U X
    have hbase : 𝟙 T.left ≫ T.hom = GoodReductionJacobian.RelativeGroupLaw.actionSource f i :=
      (Category.id_comp _).trans pullback.condition
    have hx : GoodReductionJacobian.schemeHomOverComp (𝟙 T.left) hbase
        (overHomEquivSchemeHomOver T f x) = L.actionFstPoint i :=
      Subtype.ext (Category.id_comp _)
    have hy : GoodReductionJacobian.schemeHomOverComp (𝟙 T.left) hbase
        (overHomEquivSchemeHomOver T f y) = L.actionSndPoint i :=
      Subtype.ext (Category.id_comp _)
    have h := L.mul_natural T.hom (GoodReductionJacobian.RelativeGroupLaw.actionSource f i)
      (𝟙 T.left) hbase
      (overHomEquivSchemeHomOver T f x) (overHomEquivSchemeHomOver T f y)
    rw [hx, hy] at h
    exact (congrArg Subtype.val (L.overHomEquivSchemeHomOver_mul T x y)).trans (by
      rw [L.action_def]
      exact (Category.id_comp _).symm.trans (congrArg Subtype.val h))
  rw [← haction]
  exact hp.map (Over.forget S)

theorem
    _root_.GoodReductionJacobian.RelativeGroupLaw.exists_pullback_iso_pullback_of_comp_eq_one_iff
    (k : Type u) [CommRing k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
    (q : SchemeHomOver f fQ)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q))
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
        ∃ y : SchemeHomOver t (i ≫ f),
          NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) :
    ∃ e : pullback q.val q.val ≅ pullback (i ≫ f) f,
      e.hom ≫ pullback.snd (i ≫ f) f = pullback.snd q.val
      q.val := by
  have h := L.isPullback_action_of_comp_eq_one_iff k f i fQ LQ q hq hker
  exact ⟨h.isoPullback.symm, h.isoPullback_inv_snd⟩

end AbelianVarieties.NOSProofs.KernelTorsor
end

section

namespace AbelianVarieties.NOSProofs.KernelPoints


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem _root_.GoodReductionJacobian.RelativeGroupLaw.exists_schemeHomOver_pullback_unit_equiv_ker
    {R : Type u} [CommRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (u : SchemeHomOver g f) :
    ∃ e : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        SchemeHomOver t (pullback.snd u.val (L.one (𝟙 (Spec (CommRingCat.of R)))).val) ≃
          {x : SchemeHomOver t g // NeronModelInfra.schemeHomOverComp x u = L.one t},
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (y : SchemeHomOver t (pullback.snd u.val (L.one (𝟙 (Spec (CommRingCat.of R)))).val)),
        ((e t y : {_x : SchemeHomOver t g // _}) : SchemeHomOver t g).val =
          y.val ≫ pullback.fst u.val (L.one (𝟙 (Spec (CommRingCat.of R)))).val :=
  ⟨fun t => L.unitKernelPointEquiv u t, fun _ _ => rfl⟩

/-- The action of the actual identity fibre of a group homomorphism gives its kernel pair. -/
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.isPullback_action_pullback_unit
    {R : Type u} [CommRing R] {G Q : Scheme.{u}}
    {f : G ⟶ Spec (CommRingCat.of R)} {g : Q ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (LQ : RelativeGroupLaw R g) (q : SchemeHomOver f g)
    (hq : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q)) :
    let i := pullback.fst q.val (LQ.one (𝟙 (Spec (CommRingCat.of R)))).val
    IsPullback (L.action i) (pullback.snd (i ≫ f) f) q.val q.val := by
  let unit := LQ.one (𝟙 (Spec (CommRingCat.of R)))
  let i := pullback.fst q.val unit.val
  have : Mono unit.val := mono_of_mono_fac unit.property
  have : Mono i := inferInstanceAs (Mono (pullback.fst q.val unit.val))
  refine L.isPullback_action_of_comp_eq_one_iff R f i g LQ q hq ?_
  intro T t x
  constructor
  · intro hx
    let y := (LQ.unitKernelPointEquiv q t).symm ⟨x, hx⟩
    refine ⟨⟨y.val, by rw [LQ.unitKernel_fst_comp_base q]; exact y.property⟩,
      Subtype.ext (LQ.unitKernelPointEquiv_symm_comp_fst q t ⟨x, hx⟩)⟩
  · rintro ⟨y, hy⟩
    exact LQ.comp_eq_one_of_unitKernel_lift q x y.val (congrArg Subtype.val hy)

end AbelianVarieties.NOSProofs.KernelPoints
end
