/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Nyll.SchemeTheory.CategoryTheory.OverPullbackLeft
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackSections
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModulePullbackBaseChange

/-! # Relative Picard classes of a pointed family

The left pullback functor supplies the composition laws on test schemes.
A cartesian square computes each fibre. Pullback on sheaves then descends
to isomorphism classes because it preserves the triviality of the restriction
to the chosen section.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C T T' : Scheme.{u}}
  (c : C ⟶ Spec (.of R)) {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)}

/-- Base change of the family along objects of the slice category. -/
def baseChangeFunctor : Over (Spec (.of R)) ⥤ Scheme.{u} :=
  Over.pullbackLeft c ⋙ Over.forget C

/-- Use the native pullback map so both projection formulas reduce directly. -/
def baseChangeSnd (s : SchemeHomOver t' t) : pullback c t' ⟶ pullback c t :=
  pullback.map c t' c t (𝟙 C) s.val (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) ((Category.comp_id _).trans s.property.symm)

theorem baseChangeSnd_over_curve (s : SchemeHomOver t' t) :
    baseChangeSnd c s ≫ pullback.fst c t = pullback.fst c t' :=
  Over.w ((Over.pullbackLeft c).map (schemeHomOverToOverHom s))

theorem baseChangeSnd_over_test (s : SchemeHomOver t' t) :
    baseChangeSnd c s ≫ pullback.snd c t = pullback.snd c t' ≫ s.val :=
  pullback.lift_snd _ _ _

/-- Postcompose a morphism over the base. -/
def postComp {X : Scheme.{u}} {x : X ⟶ Spec (.of R)}
    (φ : SchemeHomOver t x) (ψ : SchemeHomOver t' t) : SchemeHomOver t' x :=
  ⟨ψ.val ≫ φ.val, (NeronModelInfra.schemeHomOverComp ψ φ).property⟩

theorem baseChangeSnd_id (t : T ⟶ Spec (.of R)) :
    baseChangeSnd c (⟨𝟙 T, Category.id_comp t⟩ : SchemeHomOver t t) = 𝟙 (pullback c t) :=
  (baseChangeFunctor c).map_id (Over.mk t)

theorem baseChangeSnd_comp {X X' : Scheme.{u}} {x : X ⟶ Spec (.of R)} {x' : X' ⟶ Spec (.of R)}
    {t' : T' ⟶ Spec (.of R)} (φ : SchemeHomOver x x') (ψ : SchemeHomOver t' x) :
    baseChangeSnd c ψ ≫ baseChangeSnd c φ = baseChangeSnd c (postComp φ ψ) :=
  ((baseChangeFunctor c).map_comp (schemeHomOverToOverHom ψ) (schemeHomOverToOverHom φ)).symm

section ChangeCurve

variable {c} {C' : Scheme.{u}} {c' : C' ⟶ Spec (.of R)} (f : C' ⟶ C) (hf : f ≫ c = c')

/-- Keep the native map so isomorphisms of curves remain isomorphisms by inference. -/
def curveChange (t : T ⟶ Spec (.of R)) : pullback c' t ⟶ pullback c t :=
  pullback.map c' t c t f (𝟙 T) (𝟙 _) ((Category.comp_id _).trans hf.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem curveChange_to_curve (t : T ⟶ Spec (.of R)) :
    curveChange f hf t ≫ pullback.fst c t = pullback.fst c' t ≫ f :=
  pullback.lift_fst _ _ _

theorem curveChange_snd (t : T ⟶ Spec (.of R)) :
    curveChange f hf t ≫ pullback.snd c t = pullback.snd c' t :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem curveChange_baseChangeSnd (ψ : SchemeHomOver t' t) :
    curveChange f hf t' ≫ baseChangeSnd c ψ = baseChangeSnd c' ψ ≫ curveChange f hf t := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeSnd_over_curve, curveChange_to_curve, Category.assoc,
      curveChange_to_curve, ← Category.assoc, baseChangeSnd_over_curve]
  · rw [Category.assoc, baseChangeSnd_over_test, ← Category.assoc, curveChange_snd,
      Category.assoc, curveChange_snd, baseChangeSnd_over_test]

end ChangeCurve

section Fibre

variable (t) {k : Type u} [Field k] (s : Spec (.of k) ⟶ T)
  (x : Spec (.of k) ⟶ Spec (.of R)) (hx : s ≫ t = x)

/-- Structure morphism of the fibre of the base-changed family. -/
def fibreAt : pullback (pullback.snd c t) s ⟶ Spec (.of k) := pullback.snd _ _

include hx in
theorem fibreSquare :
    IsPullback (pullback.fst (pullback.snd c t) s ≫ pullback.fst c t) (fibreAt c t s) c x := by
  rw [← hx]
  exact (IsPullback.of_hasPullback _ s).paste_horiz (IsPullback.of_hasPullback c t)

/-- Identify an iterated fibre with the fibre over the composite point. -/
def fibreIso (hx : s ≫ t = x) : pullback (pullback.snd c t) s ≅ pullback c x :=
  (fibreSquare c t s x hx).isoPullback

include hx

@[reassoc] theorem fibreIso_hom_snd :
    (fibreIso c t s x hx).hom ≫ pullback.snd c x = fibreAt c t s :=
  (fibreSquare c t s x hx).isoPullback_hom_snd

@[reassoc] theorem fibreIso_hom_fst :
    (fibreIso c t s x hx).hom ≫ pullback.fst c x =
      pullback.fst (pullback.snd c t) s ≫ pullback.fst c t :=
  (fibreSquare c t s x hx).isoPullback_hom_fst

theorem fibreIso_inv_fibreAt :
    (fibreIso c t s x hx).inv ≫ fibreAt c t s = pullback.snd c x :=
  (Iso.inv_comp_eq _).mpr (fibreIso_hom_snd c t s x hx).symm

theorem fibreIso_hom_baseChangeSnd :
    (fibreIso c t s x hx).hom ≫ baseChangeSnd c (⟨s, hx⟩ : SchemeHomOver x t) =
      pullback.fst (pullback.snd c t) s := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeSnd_over_curve, fibreIso_hom_fst]
  · rw [Category.assoc, baseChangeSnd_over_test, fibreIso_hom_snd_assoc, pullback.condition]
    rfl

end Fibre

variable (ε : SchemeHomOver (𝟙 (Spec (.of R))) c)

/-- The section used for rigidification after base change. -/
def rigSection (t : T ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) :
    T ⟶ pullback c t :=
  pullback.lift (t ≫ ε.val) (𝟙 T)
    ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) ε.property).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

theorem rigSection_baseChangeSnd (g : SchemeHomOver t' t) :
    rigSection c t' ε ≫ baseChangeSnd c g = g.val ≫ rigSection c t ε := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeSnd_over_curve, Category.assoc, rigSection, rigSection,
      pullback.lift_fst, pullback.lift_fst, ← Category.assoc, g.property]
  · rw [Category.assoc, baseChangeSnd_over_test, Category.assoc, rigSection, rigSection,
      pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp, Category.comp_id]

/-- A line bundle with trivial restriction. No choice of trivialization is stored. -/
structure RigidifiedLineBundle (c : C ⟶ Spec (.of R))
    (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) (t : T ⟶ Spec (.of R)) where
  /-- The underlying module on the base-changed scheme. -/
  L : (pullback c t).Modules
  /-- The underlying module is invertible. -/
  isInvertible : Scheme.Modules.IsInvertible L
  /-- The restriction along the section admits a trivialization. -/
  rigidified : Nonempty ((Scheme.Modules.pullback (rigSection c t ε)).obj L ≅
    SheafOfModules.unit T.ringCatSheaf)

namespace RigidifiedLineBundle

variable {c ε}

/-- The trivial rigidified line bundle. -/
def unit (t : T ⟶ Spec (.of R)) : RigidifiedLineBundle c ε t :=
  ⟨_, Scheme.Modules.IsInvertible.unit _, ⟨Scheme.Modules.pullbackUnitIso _⟩⟩

instance (t : T ⟶ Spec (.of R)) : Inhabited (RigidifiedLineBundle c ε t) := ⟨unit t⟩

/-- A map of pointed families acts on rigidified bundles by inverse image. -/
def pullbackSquare {A : Type u} [CommRing A] {C' : Scheme.{u}} {c' : C' ⟶ Spec (.of A)}
    {t' : T' ⟶ Spec (.of A)} {ε' : SchemeHomOver (𝟙 (Spec (.of A))) c'}
      (M : RigidifiedLineBundle c ε t)
    (u : pullback c' t' ⟶ pullback c t) (v : T' ⟶ T)
    (sq : rigSection c' t' ε' ≫ u = v ≫ rigSection c t ε) :
    RigidifiedLineBundle c' ε' t' :=
  ⟨_, M.isInvertible.pullback u, M.rigidified.map fun trivialization =>
    Stacks.Cech.pullbackSquareIso _ u v _ sq M.L ≪≫
      (Scheme.Modules.pullback v).mapIso trivialization ≪≫ Scheme.Modules.pullbackUnitIso v⟩

/-- Pull back a rigidified line bundle along a map of test schemes. -/
def pullbackAlong (M : RigidifiedLineBundle c ε t) (ψ : SchemeHomOver t' t) :
    RigidifiedLineBundle c ε t' :=
  M.pullbackSquare (baseChangeSnd c ψ) ψ.val (rigSection_baseChangeSnd c ε ψ)

instance setoid (t : T ⟶ Spec (.of R)) : Setoid (RigidifiedLineBundle c ε t) :=
  ⟨fun M N => Nonempty (M.L ≅ N.L), (isIsomorphicSetoid _).iseqv.comap L⟩

theorem pullbackAlong_congr {M M' : RigidifiedLineBundle c ε t} (ψ : SchemeHomOver t' t)
    (h : Nonempty (M.L ≅ M'.L)) :
    Nonempty ((M.pullbackAlong ψ).L ≅ (M'.pullbackAlong ψ).L) :=
  h.map (Scheme.Modules.pullback (baseChangeSnd c ψ)).mapIso

variable (c ε)

/-- Isomorphism classes of rigidified line bundles. -/
def Classes (t : T ⟶ Spec (.of R)) := Quotient (setoid (c := c) (ε := ε) t)

variable {c ε}

/-- Pullback on isomorphism classes of rigidified line bundles. -/
def classesMap (ψ : SchemeHomOver t' t) : Classes c ε t → Classes c ε t' :=
  Quotient.lift (fun M : RigidifiedLineBundle c ε t => Quotient.mk _ (M.pullbackAlong ψ))
    (fun _ _ eq => Quotient.sound (pullbackAlong_congr ψ eq))

/-- Comparison isomorphism for pullback along the identity. -/
def pullbackAlongIdIso (M : RigidifiedLineBundle c ε t) :
    (M.pullbackAlong ⟨𝟙 T, Category.id_comp t⟩).L ≅ M.L :=
  (Scheme.Modules.pullbackCongr ((baseChangeFunctor c).map_id (Over.mk t))).app M.L ≪≫
    (Scheme.Modules.pullbackId _).app M.L

/-- Comparison isomorphism for two successive pullbacks. -/
def pullbackAlongPullbackAlongIso {T'' : Scheme.{u}} {t'' : T'' ⟶ Spec (.of R)}
    (M : RigidifiedLineBundle c ε t) (ψ : SchemeHomOver t' t) (φ : SchemeHomOver t'' t') :
    ((M.pullbackAlong ψ).pullbackAlong φ).L ≅ (M.pullbackAlong (postComp ψ φ)).L :=
  ((Scheme.Modules.pullbackCongr ((baseChangeFunctor c).map_comp
      (schemeHomOverToOverHom φ) (schemeHomOverToOverHom ψ))).app M.L ≪≫
    ((Scheme.Modules.pullbackComp _ _).app M.L).symm).symm

end RigidifiedLineBundle

open RigidifiedLineBundle

/-- The relative Picard presheaf of rigidified line bundle classes. -/
def relPicardPresheaf : (Over (Spec (.of R)))ᵒᵖ ⥤ Type (u + 1) where
  obj X := Classes c ε X.unop.hom
  map {X Y} φ := TypeCat.ofHom (classesMap (c := c) (ε := ε)
    (overHomToSchemeHomOver (g := Y.unop.hom) (f := X.unop.hom) φ.unop))
  map_id X := by
    apply TypeCat.homEquiv.injective
    funext q
    refine Quotient.inductionOn q fun M => Quotient.sound ⟨?_⟩
    exact M.pullbackAlongIdIso
  map_comp {X Y Z} φ ψ := by
    apply TypeCat.homEquiv.injective
    funext q
    refine Quotient.inductionOn q fun M => Quotient.sound ⟨?_⟩
    exact (M.pullbackAlongPullbackAlongIso (overHomToSchemeHomOver φ.unop)
      (overHomToSchemeHomOver ψ.unop)).symm

/-- The class of the trivial line bundle. -/
def relPicardPresheaf.unitClass (X : Over (Spec (.of R))) :
    (relPicardPresheaf c ε).obj (Opposite.op X) :=
  Quotient.mk _ (RigidifiedLineBundle.unit X.hom)

end AlgebraicGeometry.RelPicard
