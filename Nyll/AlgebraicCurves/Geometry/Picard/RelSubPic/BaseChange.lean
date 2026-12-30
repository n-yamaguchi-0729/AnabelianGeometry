/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase

import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Restriction of pointed Picard subfunctors -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve

namespace BaseChange

section Transport

variable {X Y T : Scheme.{u}} {p : X ⟶ T} {q : Y ⟶ T}

/-- Restriction along a point only depends on the family over its test scheme. -/
def testAtPoints (p : X ⟶ T) (M : X.Modules) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ T),
    IsAlgEquivZero (pullback.snd p s) ((Scheme.Modules.pullback (pullback.fst p s)).obj M)

theorem testAtPoints.pull (u : Y ⟶ X) (hu : u ≫ p = q) {M : X.Modules} {N : Y.Modules}
    (e : (Scheme.Modules.pullback u).obj M ≅ N) (h : testAtPoints p M) :
    testAtPoints q N := by
  intro k _ _ s
  let a := pullback.fst q s
  let b := pullback.snd q s
  let j : pullback q s ⟶ pullback p s :=
    pullback.lift (a ≫ u) b (by rw [Category.assoc, hu]; exact pullback.condition)
  have over : j ≫ pullback.snd p s = b := pullback.lift_snd _ _ _
  exact ((h k s).pullback j over).of_iso
    (Stacks.Cech.pullbackSquareIso u _ a j (pullback.lift_fst _ _ _) M ≪≫
      (Scheme.Modules.pullback a).mapIso e)

theorem testAtPoints_iff (i : X ≅ Y) (hi : i.hom ≫ q = p) (M : X.Modules) :
    testAtPoints q ((Scheme.Modules.pullback i.inv).obj M) ↔ testAtPoints p M :=
  ⟨testAtPoints.pull i.hom hi
    (Scheme.Modules.isoPullbackInvOfIso i.symm (N := M) (Iso.refl _)).symm,
    testAtPoints.pull i.inv ((Iso.inv_comp_eq _).mpr hi.symm) (Iso.refl _)⟩

end Transport

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) (R' : Type u) [CommRing R'] [Algebra R R']

/-- The canonical isomorphism comparing iterated scalar extension with the composite base
morphism.
-/
def κ {T : Scheme.{u}} (t' : T ⟶ Spec (.of R')) :
    pullback (baseChange R c R') t' ≅ pullback c (t' ≫ specMap R R') :=
  pullbackLeftPullbackSndIso c (specMap R R') t'

theorem κ_hom_snd {T : Scheme.{u}} (t' : T ⟶ Spec (.of R')) :
    (κ c R' t').hom ≫ pullback.snd c (t' ≫ specMap R R') = pullback.snd (baseChange R c R') t' :=
  pullbackLeftPullbackSndIso_hom_snd _ _ _

theorem κ_hom_fst {T : Scheme.{u}} (t' : T ⟶ Spec (.of R')) :
    (κ c R' t').hom ≫ pullback.fst c (t' ≫ specMap R R') =
      pullback.fst (baseChange R c R') t' ≫ pullback.fst c (specMap R R') :=
  pullbackLeftPullbackSndIso_hom_fst _ _ _
omit [Algebra R R'] in
theorem rigSection_fst' {T : Scheme.{u}} (cc : C ⟶ Spec (.of R')) (t : T ⟶ Spec
    (.of R'))
    (e : SchemeHomOver (𝟙 (Spec (.of R'))) cc) :
    rigSection cc t e ≫ pullback.fst cc t = t ≫ e.val :=
  pullback.lift_fst _ _ _
omit [Algebra R R'] in
theorem rigSection_snd' {T : Scheme.{u}} (cc : C ⟶ Spec (.of R')) (t : T ⟶ Spec
    (.of R'))
    (e : SchemeHomOver (𝟙 (Spec (.of R'))) cc) :
    rigSection cc t e ≫ pullback.snd cc t = 𝟙 T :=
  pullback.lift_snd _ _ _
omit [Algebra R R'] in
theorem baseChangeSnd_fst' {T T' : Scheme.{u}} (cc : C ⟶ Spec (.of R'))
    {t : T ⟶ Spec (.of R')} {t' : T' ⟶ Spec (.of R')} (ψ : SchemeHomOver
      t' t) :
    baseChangeSnd cc ψ ≫ pullback.fst cc t = pullback.fst cc t' :=
  baseChangeSnd_over_curve cc ψ
omit [Algebra R R'] in
theorem baseChangeSnd_snd' {T T' : Scheme.{u}} (cc : C ⟶ Spec (.of R'))
    {t : T ⟶ Spec (.of R')} {t' : T' ⟶ Spec (.of R')} (ψ : SchemeHomOver
      t' t) :
    baseChangeSnd cc ψ ≫ pullback.snd cc t = pullback.snd cc t' ≫ ψ.val :=
  baseChangeSnd_over_test cc ψ

theorem rigSection_κ_hom {T : Scheme.{u}} (t' : T ⟶ Spec (.of R')) :
    rigSection (baseChange R c R') t' (sectionBaseChange R' ε) ≫ (κ c R' t').hom =
      rigSection c (t' ≫ specMap R R') ε := by
  apply pullback.hom_ext
  · rw [Category.assoc, κ_hom_fst, ← Category.assoc, rigSection_fst', rigSection_fst']
    rw [Category.assoc, sectionBaseChange_coe_fst, Category.assoc]
  · rw [Category.assoc, κ_hom_snd, rigSection_snd', rigSection_snd']

theorem rigSection_κ_inv {T : Scheme.{u}} (t' : T ⟶ Spec (.of R')) :
    rigSection c (t' ≫ specMap R R') ε ≫ (κ c R' t').inv =
      rigSection (baseChange R c R') t' (sectionBaseChange R' ε) :=
  (Iso.comp_inv_eq _).mpr (rigSection_κ_hom c ε R' t').symm

/-- View a morphism over the extended base as one over the original base. -/
def overR {T T'' : Scheme.{u}} {t' : T ⟶ Spec (.of R')} {t'' : T'' ⟶ Spec
    (.of R')}
    (ψ : SchemeHomOver t'' t') : SchemeHomOver (t'' ≫ specMap R R') (t' ≫ specMap R R') :=
  overHomToSchemeHomOver ((Over.map (specMap R R')).map (schemeHomOverToOverHom ψ))

theorem baseChangeSnd_κ_hom {T T'' : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    {t'' : T'' ⟶ Spec (.of R')} (ψ : SchemeHomOver t'' t') :
    baseChangeSnd (baseChange R c R') ψ ≫ (κ c R' t').hom =
      (κ c R' t'').hom ≫ baseChangeSnd c (overR R' ψ) := by
  apply pullback.hom_ext
  · rw [Category.assoc, κ_hom_fst, ← Category.assoc, baseChangeSnd_over_curve,
      Category.assoc, baseChangeSnd_over_curve, κ_hom_fst]
  · rw [Category.assoc, κ_hom_snd, baseChangeSnd_over_test, Category.assoc,
      baseChangeSnd_over_test, ← Category.assoc, κ_hom_snd]
    rfl

theorem baseChangeSnd_κ_inv {T T'' : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    {t'' : T'' ⟶ Spec (.of R')} (ψ : SchemeHomOver t'' t') :
    baseChangeSnd c (overR R' ψ) ≫ (κ c R' t').inv = (κ c R' t'').inv ≫ baseChangeSnd
      (baseChange R c R') ψ := by
  apply (Iso.comp_inv_eq _).mpr
  rw [Category.assoc, baseChangeSnd_κ_hom, Iso.inv_hom_id_assoc]

/-- Transport a rigidified line bundle to the original base. -/
def toR {T : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    (M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t') :
    RigidifiedLineBundle c ε (t' ≫ specMap R R') :=
  M.pullbackSquare (κ c R' t').inv (𝟙 T)
    ((rigSection_κ_inv c ε R' t').trans (Category.id_comp _).symm)

/-- Transport a rigidified line bundle to the extended base. -/
def ofR {T : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    (M : RigidifiedLineBundle c ε (t' ≫ specMap R R')) :
    RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t' :=
  M.pullbackSquare (κ c R' t').hom (𝟙 T)
    ((rigSection_κ_hom c ε R' t').trans (Category.id_comp _).symm)

/-- Returning to the original base recovers the bundle. -/
def toR_ofR_iso {T : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    (M : RigidifiedLineBundle c ε (t' ≫ specMap R R')) : (toR c ε R' (ofR c ε R' M)).L ≅ M.L :=
  (Scheme.Modules.isoPullbackInvOfIso (κ c R' t') (N := M.L) (Iso.refl _)).symm

/-- Returning to the extended base recovers the bundle. -/
def ofR_toR_iso {T : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    (M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t') :
    (ofR c ε R' (toR c ε R' M)).L ≅ M.L :=
  (Scheme.Modules.isoPullbackInvOfIso (κ c R' t').symm (N := M.L) (Iso.refl _)).symm

/-- Transport to the original base commutes with pullback. -/
def toR_pullbackAlong_iso {T T'' : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    {t'' : T'' ⟶ Spec (.of R')} (ψ : SchemeHomOver t'' t')
    (M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t') :
    ((toR c ε R' M).pullbackAlong (overR R' ψ)).L ≅ (toR c ε R' (M.pullbackAlong ψ)).L :=
  Stacks.Cech.pullbackSquareIso _ _ _ _ (baseChangeSnd_κ_inv c R' ψ) M.L

/-- Transport to the original base preserves the trivial bundle. -/
def toR_unit_iso {T : Scheme.{u}} (t' : T ⟶ Spec (.of R')) :
    (toR c ε R' (RigidifiedLineBundle.unit t')).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) (t' ≫ specMap R R')).L :=
  Scheme.Modules.pullbackUnitIso _

theorem fibrewiseAlgEquivZero_toR_iff {T : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    (M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t') :
    FibrewiseAlgEquivZero (toR c ε R' M) ↔ FibrewiseAlgEquivZero M :=
  testAtPoints_iff (κ c R' t') (κ_hom_snd c R' t') M.L

/-- The induced equivalence on rigidified line bundle classes. -/
def classesEquiv {T : Scheme.{u}} (t' : T ⟶ Spec (.of R')) :
    RigidifiedLineBundle.Classes (baseChange R c R') (sectionBaseChange R' ε) t' ≃
      RigidifiedLineBundle.Classes c ε (t' ≫ specMap R R') where
  toFun := Quotient.map (toR c ε R') fun _ _ eq =>
    ⟨(Scheme.Modules.pullback (κ c R' t').inv).mapIso eq.some⟩
  invFun := Quotient.map (ofR c ε R') fun _ _ eq =>
    ⟨(Scheme.Modules.pullback (κ c R' t').hom).mapIso eq.some⟩
  left_inv x := Quotient.inductionOn x fun M => Quotient.sound ⟨ofR_toR_iso c ε R' M⟩
  right_inv x := Quotient.inductionOn x fun M => Quotient.sound ⟨toR_ofR_iso c ε R' M⟩

theorem classesEquiv_classesMap {T T'' : Scheme.{u}}
    {t' : T ⟶ Spec (.of R')} {t'' : T'' ⟶ Spec (.of R')} (ψ :
      SchemeHomOver t'' t')
    (x : RigidifiedLineBundle.Classes (baseChange R c R') (sectionBaseChange R' ε) t') :
    classesEquiv c ε R' t'' (RigidifiedLineBundle.classesMap ψ x) =
      RigidifiedLineBundle.classesMap (overR R' ψ) (classesEquiv c ε R' t' x) :=
  Quotient.inductionOn x fun M => Quotient.sound ⟨(toR_pullbackAlong_iso c ε R' ψ M).symm⟩

/-- Inverse image of the specified subsets of classes along the comparison. -/
def restrict (P : SubPicCondition c ε) :
    SubPicCondition (baseChange R c R') (sectionBaseChange R' ε) where
  family :=
    { obj := fun X => {x | P.onClasses _ (classesEquiv c ε R' X.unop.hom x)}
      map := by
        intro X Y f x hx
        let ψ : SchemeHomOver Y.unop.hom X.unop.hom := ⟨f.unop.left, Over.w f.unop⟩
        change P.onClasses _ (classesEquiv c ε R' Y.unop.hom (RigidifiedLineBundle.classesMap ψ x))
        erw [classesEquiv_classesMap c ε R' ψ x]
        exact P.onClasses_classesMap (overR R' ψ) _ hx }
  pointed X := P.congr _ _ _ ⟨(toR_unit_iso c ε R' X.hom).symm⟩ (P.unit_mem _)

@[simp] theorem restrict_P (P : SubPicCondition c ε) {T : Scheme.{u}} (t' : T ⟶ Spec
    (.of R'))
    (M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t') :
    (restrict c ε R' P).P t' M ↔ P.P (t' ≫ specMap R R') (toR c ε R' M) := Iff.rfl

theorem restrict_algEquivZeroCut :
    restrict c ε R' (algEquivZeroCut c ε) = algEquivZeroCut (baseChange R c R')
      (sectionBaseChange R' ε) :=
  SubPicCondition.ext fun _ M => fibrewiseAlgEquivZero_toR_iff c ε R' M

theorem onClasses_classesEquiv (P : SubPicCondition c ε) {T : Scheme.{u}} (t' : T ⟶ Spec
    (.of R'))
    (x : RigidifiedLineBundle.Classes (baseChange R c R') (sectionBaseChange R' ε) t') :
    P.onClasses (t' ≫ specMap R R') (classesEquiv c ε R' t' x) ↔ (restrict c ε R' P).onClasses
      t' x := Iff.rfl

/-- Compare the restricted subpresheaf with its base change. -/
def relSubPicPresheafRestrictIso (P : SubPicCondition c ε) :
    relSubPicPresheaf (baseChange R c R') (sectionBaseChange R' ε) (restrict c ε R' P) ≅
      (Over.map (specMap R R')).op ⋙ relSubPicPresheaf c ε P :=
  NatIso.ofComponents (fun X => Equiv.toIso
    ((classesEquiv c ε R' X.unop.hom).subtypeEquiv fun x =>
      (onClasses_classesEquiv c ε R' P X.unop.hom x).symm)) fun {X Y} f => by
    apply TypeCat.homEquiv.injective
    exact funext fun x => Subtype.ext
      (classesEquiv_classesMap c ε R' (overHomToSchemeHomOver f.unop) x.val)

/-- The comparison for the fibrewise algebraically trivial locus. -/
def relSubPicPresheafAlgEquivZeroCutIso :
    relSubPicPresheaf (baseChange R c R') (sectionBaseChange R' ε)
        (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) ≅
      (Over.map (specMap R R')).op ⋙ relSubPicPresheaf c ε (algEquivZeroCut c ε) :=
  (eqToIso (congrArg (relSubPicPresheaf _ _) (restrict_algEquivZeroCut c ε R').symm)) ≪≫
    relSubPicPresheafRestrictIso c ε R' (algEquivZeroCut c ε)

@[simp] theorem relSubPicPresheafRestrictIso_hom_app_coe (P : SubPicCondition c ε)
    (X : (Over (Spec (.of R')))ᵒᵖ)
    (x : (relSubPicPresheaf (baseChange R c R') (sectionBaseChange R' ε) (restrict c ε R'
      P)).obj X) :
    ((relSubPicPresheafRestrictIso c ε R' P).hom.app X x).val =
      classesEquiv c ε R' X.unop.hom x.val :=
  rfl

@[simp] theorem relSubPicPresheafRestrictIso_inv_app_coe (P : SubPicCondition c ε)
    (X : (Over (Spec (.of R')))ᵒᵖ)
    (y : ((Over.map (specMap R R')).op ⋙ relSubPicPresheaf c ε P).obj X) :
    ((relSubPicPresheafRestrictIso c ε R' P).inv.app X y).val = (classesEquiv c ε R'
      X.unop.hom).symm y.val :=
  rfl

end BaseChange

end AlgebraicGeometry.RelPicard

end
