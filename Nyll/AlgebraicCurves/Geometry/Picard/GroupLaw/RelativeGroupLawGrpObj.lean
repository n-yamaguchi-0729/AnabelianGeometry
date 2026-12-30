/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.Algebra.Group.TransferInstance

/-! # Relative group schemes and groups of sections -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory NeronModelInfra
open scoped CategoryTheory.MonObj

namespace GoodReductionJacobian

variable {R : Type u} [CommRing R] {A : Scheme.{u}}

/-- Identify slice morphisms with morphisms over the base. -/
def overHomEquivSchemeHomOver (T : Over (Spec (.of R))) (f : A ⟶ Spec (.of R)) :
    (T ⟶ Over.mk f) ≃ SchemeHomOver T.hom f :=
  (triangleEquiv T.hom f).symm

@[simp] theorem overHomEquivSchemeHomOver_apply_coe
    (T : Over (Spec (.of R))) (f : A ⟶ Spec (.of R))
    (φ : T ⟶ Over.mk f) : (overHomEquivSchemeHomOver T f φ).val = φ.left := rfl

@[simp] theorem overHomEquivSchemeHomOver_symm_apply_left
    (T : Over (Spec (.of R))) (f : A ⟶ Spec (.of R))
    (x : SchemeHomOver T.hom f) : ((overHomEquivSchemeHomOver T f).symm x).left = x.val := rfl

theorem overHomToSchemeHomOver_injective
    {f : A ⟶ Spec (.of R)} {T : Scheme.{u}}
    {t : T ⟶ Spec (.of R)} :
    Function.Injective
      (overHomToSchemeHomOver : (Over.mk t ⟶ Over.mk f) → SchemeHomOver t f) :=
  (overHomEquivSchemeHomOver (Over.mk t) f).injective

/-- Transport the slice hom groups. Naturality reduces to precomposition in the slice. -/
def relativeGroupLawOfGrpObj (R : Type u) [CommRing R] {A : Scheme.{u}}
    (f : A ⟶ Spec (.of R)) [GrpObj (Over.mk f)] : RelativeGroupLaw R f :=
  RelativeGroupLaw.ofPointGroups (fun _ t => (triangleEquiv t f).group) (by
    intro T T' t t' ψ hψ x y
    let a : Over.mk t' ⟶ Over.mk t := Over.homMk ψ hψ
    apply (triangleEquiv t' f).injective
    change a ≫ schemeHomOverToOverHom (overHomToSchemeHomOver
        (schemeHomOverToOverHom x * schemeHomOverToOverHom y)) =
      schemeHomOverToOverHom (overHomToSchemeHomOver
        ((a ≫ schemeHomOverToOverHom x) * (a ≫ schemeHomOverToOverHom y)))
    simp only [schemeHomOverToOverHom_overHomToSchemeHomOver, MonObj.comp_mul])

@[simp] theorem relativeGroupLawOfGrpObj_mul
    {f : A ⟶ Spec (.of R)} [GrpObj (Over.mk f)] {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f) :
    (relativeGroupLawOfGrpObj R f).mul t x y =
      overHomToSchemeHomOver (schemeHomOverToOverHom x * schemeHomOverToOverHom y) := rfl

@[simp] theorem relativeGroupLawOfGrpObj_one
    {f : A ⟶ Spec (.of R)} [GrpObj (Over.mk f)] {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) :
    (relativeGroupLawOfGrpObj R f).one t =
      overHomToSchemeHomOver (1 : Over.mk t ⟶ Over.mk f) := rfl

@[simp] theorem relativeGroupLawOfGrpObj_inv
    {f : A ⟶ Spec (.of R)} [GrpObj (Over.mk f)] {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) :
    (relativeGroupLawOfGrpObj R f).inv t x =
      overHomToSchemeHomOver (schemeHomOverToOverHom x)⁻¹ := rfl

namespace RelativeGroupLaw

variable {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f)

/-- The group-valued functor already has its transition maps in the point API. -/
def yonedaGrpObjPresheaf : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := @GrpCat.of _ (G.pointGroup X.unop.hom)
  map {X Y} h :=
    let := G.pointGroup X.unop.hom
    let := G.pointGroup Y.unop.hom
    GrpCat.ofHom (G.restrictionHom _ _ h.unop.left (Over.w h.unop))
  map_id X := by
    let := G.pointGroup X.unop.hom
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    exact fun (z : SchemeHomOver X.unop.hom f) => Subtype.ext (Category.id_comp z.val)
  map_comp {X Y Z} h k := by
    let := G.pointGroup X.unop.hom
    let := G.pointGroup Z.unop.hom
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    exact fun (z : SchemeHomOver X.unop.hom f) => Subtype.ext
      (Category.assoc k.unop.left h.unop.left z.val)

/-- Representation of the point functor by the object in the slice. -/
def overMkRepresentableBy :
    (G.yonedaGrpObjPresheaf ⋙ forget GrpCat).RepresentableBy (Over.mk f) :=
  ⟨fun {X} => (triangleEquiv X.hom f).symm, by
    intros
    rfl⟩

/-- The group object corresponding to the relative group law. -/
abbrev grpObjOverMk : GrpObj (Over.mk f) :=
  GrpObj.ofRepresentableBy _ _ G.overMkRepresentableBy

/-- Bundle evaluation before specializing to the three operations. -/
def evalPoint (X : Over (Spec (.of R))) :
    let := G.grpObjOverMk
    let := G.pointGroup X.hom
    (X ⟶ Over.mk f) →* SchemeHomOver X.hom f :=
  let := G.grpObjOverMk
  let := G.pointGroup X.hom
  ((yonedaGrpObjIsoOfRepresentableBy _ G.yonedaGrpObjPresheaf
    G.overMkRepresentableBy).hom.app (Opposite.op X)).hom

end RelativeGroupLaw

theorem RelativeGroupLaw.overHomEquivSchemeHomOver_mul {f : A ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R f)
    (T : Over (Spec (.of R))) (a b : T ⟶ Over.mk f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver T f (a * b) =
      G.mul T.hom (overHomEquivSchemeHomOver T f a) (overHomEquivSchemeHomOver T f b) := by
  intro _inst
  let := G.pointGroup T.hom
  exact map_mul (G.evalPoint T) a b

theorem RelativeGroupLaw.overHomToSchemeHomOver_mul
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) (a b : Over.mk t ⟶ Over.mk f) :
    let := G.grpObjOverMk
    overHomToSchemeHomOver (a * b) =
      G.mul t (overHomToSchemeHomOver a) (overHomToSchemeHomOver b) := by
  intro _inst
  exact G.overHomEquivSchemeHomOver_mul (Over.mk t) a b

theorem RelativeGroupLaw.overHomEquivSchemeHomOver_one {f : A ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R f)
    (T : Over (Spec (.of R))) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver T f (1 : T ⟶ Over.mk f) = G.one T.hom := by
  intro _inst
  let := G.pointGroup T.hom
  exact map_one (G.evalPoint T)

theorem RelativeGroupLaw.overHomToSchemeHomOver_one
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) :
    let := G.grpObjOverMk
    overHomToSchemeHomOver (1 : Over.mk t ⟶ Over.mk f) = G.one t := by
  intro _inst
  exact G.overHomEquivSchemeHomOver_one (Over.mk t)

theorem RelativeGroupLaw.overHomEquivSchemeHomOver_inv {f : A ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R f)
    (T : Over (Spec (.of R))) (a : T ⟶ Over.mk f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver T f a⁻¹ = G.inv T.hom (overHomEquivSchemeHomOver T f a) := by
  intro _inst
  let := G.pointGroup T.hom
  exact map_inv (G.evalPoint T) a

theorem RelativeGroupLaw.overHomToSchemeHomOver_inv
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) (a : Over.mk t ⟶ Over.mk f) :
    let := G.grpObjOverMk
    overHomToSchemeHomOver a⁻¹ = G.inv t (overHomToSchemeHomOver a) := by
  intro _inst
  exact G.overHomEquivSchemeHomOver_inv (Over.mk t) a

theorem RelativeGroupLaw.grpObjOverMk_mul_eq
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver (Over.mk f ⊗ Over.mk f) f μ[Over.mk f] =
      G.mul (Over.mk f ⊗ Over.mk f).hom
        (overHomEquivSchemeHomOver (Over.mk f ⊗ Over.mk f) f (fst (Over.mk f) (Over.mk f)))
        (overHomEquivSchemeHomOver (Over.mk f ⊗ Over.mk f) f (snd (Over.mk f) (Over.mk f))) := by
  intro _inst
  simpa only [MonObj.mul_eq_mul] using G.overHomEquivSchemeHomOver_mul (Over.mk f ⊗ Over.mk f) (fst
    (Over.mk f) (Over.mk f)) (snd (Over.mk f) (Over.mk f))

theorem RelativeGroupLaw.grpObjOverMk_one_eq
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver (𝟙_ (Over (Spec (.of R)))) f η[Over.mk f] =
      G.one (𝟙_ (Over (Spec (.of R)))).hom := by
  intro _inst
  simpa only [MonObj.one_eq_one] using G.overHomEquivSchemeHomOver_one (𝟙_ (Over (Spec (.of R))))

theorem RelativeGroupLaw.grpObjOverMk_inv_eq
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) :
    let := G.grpObjOverMk
    overHomEquivSchemeHomOver (Over.mk f) f ι[Over.mk f] =
      G.inv (Over.mk f).hom (overHomEquivSchemeHomOver (Over.mk f) f (𝟙 (Over.mk f))) := by
  intro _inst
  simpa only [GrpObj.inv_eq_inv] using G.overHomEquivSchemeHomOver_inv (Over.mk f) (𝟙 _)

theorem relativeGroupLawOfGrpObj_grpObjOverMk_mul
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f) :
    let := G.grpObjOverMk
    (relativeGroupLawOfGrpObj R f).mul t x y = G.mul t x y := by
  intro _inst
  exact G.overHomToSchemeHomOver_mul t (schemeHomOverToOverHom x) (schemeHomOverToOverHom y)

theorem relativeGroupLawOfGrpObj_grpObjOverMk_one
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) :
    let := G.grpObjOverMk
    (relativeGroupLawOfGrpObj R f).one t = G.one t := by
  intro _inst
  exact G.overHomToSchemeHomOver_one t

theorem relativeGroupLawOfGrpObj_grpObjOverMk_inv
    {f : A ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) :
    let := G.grpObjOverMk
    (relativeGroupLawOfGrpObj R f).inv t x = G.inv t x := by
  intro _inst
  exact G.overHomToSchemeHomOver_inv t (schemeHomOverToOverHom x)

theorem isCommMonObj_iff_relativeGroupLawOfGrpObj_comm {f : A ⟶ Spec (.of R)} [GrpObj (Over.mk f)] :
    IsCommMonObj (Over.mk f) ↔
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f),
        (relativeGroupLawOfGrpObj R f).mul t x y = (relativeGroupLawOfGrpObj R f).mul t y x := by
  refine (isCommMonObj_iff_isMulCommutative _).trans ⟨?_, ?_⟩
  · intro comm T t x y
    obtain ⟨⟨swap⟩⟩ := comm (Over.mk t)
    exact congrArg overHomToSchemeHomOver
      (swap (schemeHomOverToOverHom x) (schemeHomOverToOverHom y))
  · intro h X
    refine ⟨⟨fun a b => ?_⟩⟩
    apply (overHomEquivSchemeHomOver X f).injective
    have hab := h X.hom (overHomToSchemeHomOver a) (overHomToSchemeHomOver b)
    simp only [relativeGroupLawOfGrpObj_mul,
      schemeHomOverToOverHom_overHomToSchemeHomOver] at hab
    exact hab

theorem relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj {f : A ⟶ Spec (.of R)} [GrpObj
  (Over.mk f)]
    (h : IsCommMonObj (Over.mk f)) {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (x y : SchemeHomOver t f) :
    (relativeGroupLawOfGrpObj R f).mul t x y = (relativeGroupLawOfGrpObj R f).mul t y x :=
  isCommMonObj_iff_relativeGroupLawOfGrpObj_comm.mp h t x y

theorem isCommMonObj_of_relativeGroupLawOfGrpObj_comm {f : A ⟶ Spec (.of R)} [GrpObj (Over.mk f)]
    (hc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f),
      (relativeGroupLawOfGrpObj R f).mul t x y = (relativeGroupLawOfGrpObj R f).mul t y x) :
    IsCommMonObj (Over.mk f) :=
  isCommMonObj_iff_relativeGroupLawOfGrpObj_comm.mpr hc

theorem RelativeGroupLaw.isCommMonObj_grpObjOverMk_iff_mul_comm {f : A ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R f) :
    (let := G.grpObjOverMk; IsCommMonObj (Over.mk f)) ↔
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f),
        G.mul t x y = G.mul t y x := by
  let := G.grpObjOverMk
  refine (isCommMonObj_iff_relativeGroupLawOfGrpObj_comm (f := f)).trans ?_
  constructor
  · intro h T t x y
    simpa only [relativeGroupLawOfGrpObj_grpObjOverMk_mul G] using h t x y
  · intro h T t x y
    simpa only [relativeGroupLawOfGrpObj_grpObjOverMk_mul G] using h t x y

theorem RelativeGroupLaw.mul_comm_of_isProper_of_geometricallyIntegral {K : Type u} [Field K]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [GeometricallyIntegral f]
    (G : RelativeGroupLaw K f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (x y : SchemeHomOver t f) :
    G.mul t x y = G.mul t y x := by
  let := G.grpObjOverMk
  refine G.isCommMonObj_grpObjOverMk_iff_mul_comm.mp ?_ t x y
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  have : GeometricallyIntegral (Over.mk f).hom := ‹GeometricallyIntegral f›
  exact isCommMonObj_of_isProper_of_geometricallyIntegral _

end GoodReductionJacobian
