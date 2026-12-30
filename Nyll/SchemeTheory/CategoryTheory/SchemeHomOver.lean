/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Relative morphisms as arrows in a slice

Use composition in the slice for both precomposition of points and
postcomposition by a morphism over the base. Forgetting the triangle
computes the underlying scheme map in both cases.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v w

namespace NeronModelInfra

/-- Triangles with a specified target form the hom set of the slice. -/
def triangleEquiv {C : Type v} [Category.{w} C] {S U V : C} (u : U ⟶ S) (v : V ⟶ S) :
    {a : U ⟶ V // a ≫ v = u} ≃ (Over.mk u ⟶ Over.mk v) where
  toFun a := Over.homMk a.val a.property
  invFun b := ⟨b.left, Over.w b⟩
  left_inv _ := rfl
  right_inv b := Over.homMk_eta b _

/-- A scheme morphism compatible with the base maps. -/
abbrev SchemeHomOver {B Y X : Scheme.{u}} (g : Y ⟶ B) (f : X ⟶ B) :=
  Subtype (fun a : Y ⟶ X => a ≫ f = g)

namespace SchemeHomOver

/-- Transport a morphism along an equality of base maps. -/
def castBase {B Y X : Scheme.{u}} {s s' : Y ⟶ B} {f : X ⟶ B}
    (e : s = s') (a : SchemeHomOver s f) : SchemeHomOver s' f :=
  ⟨a.val, Eq.trans a.property e⟩

theorem castBase_coe {B Y X : Scheme.{u}} {s s' : Y ⟶ B} {f : X ⟶ B}
    (e : s = s') (a : SchemeHomOver s f) : (castBase e a).val = a.val :=
  rfl

end SchemeHomOver

variable {B Y X W : Scheme.{u}}

/-- Regard a morphism over the base as a morphism in the over category. -/
def schemeHomOverToOverHom {g : Y ⟶ B} {f : X ⟶ B}
    (φ : SchemeHomOver g f) : Over.mk g ⟶ Over.mk f :=
  triangleEquiv g f φ

/-- Read a morphism in the over category as a scheme morphism over the base. -/
def overHomToSchemeHomOver {g : Y ⟶ B} {f : X ⟶ B}
    (h : Over.mk g ⟶ Over.mk f) : SchemeHomOver g f :=
  (triangleEquiv g f).symm h

@[simp]
theorem schemeHomOverToOverHom_left {g : Y ⟶ B} {f : X ⟶ B}
    (φ : SchemeHomOver g f) : (schemeHomOverToOverHom φ).left = φ.val :=
  rfl

@[simp]
theorem overHomToSchemeHomOver_coe {g : Y ⟶ B} {f : X ⟶ B}
    (h : Over.mk g ⟶ Over.mk f) : (overHomToSchemeHomOver h).val = h.left :=
  rfl

@[simp]
theorem schemeHomOverEquivOverHom_apply {g : Y ⟶ B} {f : X ⟶ B}
    (φ : SchemeHomOver g f) : triangleEquiv g f φ = schemeHomOverToOverHom φ :=
  rfl

@[simp]
theorem schemeHomOverEquivOverHom_symm_apply {g : Y ⟶ B} {f : X ⟶ B}
    (h : Over.mk g ⟶ Over.mk f) :
    (triangleEquiv g f).symm h = overHomToSchemeHomOver h :=
  rfl

@[simp]
theorem overHomToSchemeHomOver_schemeHomOverToOverHom {g : Y ⟶ B} {f : X ⟶ B}
    (φ : SchemeHomOver g f) : overHomToSchemeHomOver (schemeHomOverToOverHom φ) = φ :=
  (triangleEquiv g f).symm_apply_apply φ

@[simp]
theorem schemeHomOverToOverHom_overHomToSchemeHomOver {g : Y ⟶ B} {f : X ⟶ B}
    (h : Over.mk g ⟶ Over.mk f) : schemeHomOverToOverHom (overHomToSchemeHomOver h) = h :=
  (triangleEquiv g f).apply_symm_apply h

/-- The identity morphism over the base. -/
def schemeHomOverId (f : X ⟶ B) : SchemeHomOver f f :=
  overHomToSchemeHomOver (𝟙 (Over.mk f))

@[simp]
theorem schemeHomOverId_coe (f : X ⟶ B) : (schemeHomOverId f).val = 𝟙 X :=
  rfl

/-- Composition of morphisms over the base. -/
def schemeHomOverComp {g : Y ⟶ B} {f : X ⟶ B} {e : W ⟶ B}
    (φ : SchemeHomOver g f) (ψ : SchemeHomOver f e) : SchemeHomOver g e :=
  overHomToSchemeHomOver (schemeHomOverToOverHom φ ≫ schemeHomOverToOverHom ψ)

@[simp]
theorem schemeHomOverComp_coe {g : Y ⟶ B} {f : X ⟶ B} {e : W ⟶ B}
    (φ : SchemeHomOver g f) (ψ : SchemeHomOver f e) :
    (schemeHomOverComp φ ψ).val = φ.val ≫ ψ.val :=
  rfl

/-- The induced map on points. -/
def mapPt {T A A' : Scheme.{u}} {t : T ⟶ B} {f : A ⟶ B} {f' : A' ⟶ B}
    (φ : A ⟶ A') (hφ : φ ≫ f' = f) (P : SchemeHomOver t f) : SchemeHomOver t f' :=
  schemeHomOverComp P ⟨φ, hφ⟩

@[simp]
theorem mapPt_coe {T A A' : Scheme.{u}} {t : T ⟶ B} {f : A ⟶ B} {f' : A' ⟶ B}
    (φ : A ⟶ A') (hφ : φ ≫ f' = f) (P : SchemeHomOver t f) :
    (mapPt φ hφ P).val = P.val ≫ φ :=
  rfl

theorem schemeHomOverComp_assoc {V : Scheme.{u}} {g : Y ⟶ B} {f : X ⟶ B} {e : W ⟶ B}
    {d : V ⟶ B} (φ : SchemeHomOver g f) (ψ : SchemeHomOver f e) (χ : SchemeHomOver e d) :
    schemeHomOverComp (schemeHomOverComp φ ψ) χ =
      schemeHomOverComp φ (schemeHomOverComp ψ χ) := by
  apply (triangleEquiv g d).injective
  change schemeHomOverToOverHom (schemeHomOverComp (schemeHomOverComp φ ψ) χ) =
    schemeHomOverToOverHom (schemeHomOverComp φ (schemeHomOverComp ψ χ))
  simp only [schemeHomOverComp, schemeHomOverToOverHom_overHomToSchemeHomOver, Category.assoc]

@[simp]
theorem schemeHomOverComp_id_left {g : Y ⟶ B} {f : X ⟶ B} (φ : SchemeHomOver g f) :
    schemeHomOverComp (schemeHomOverId g) φ = φ := by
  unfold schemeHomOverComp schemeHomOverId
  rw [schemeHomOverToOverHom_overHomToSchemeHomOver, Category.id_comp,
    overHomToSchemeHomOver_schemeHomOverToOverHom]

@[simp]
theorem schemeHomOverComp_id_right {g : Y ⟶ B} {f : X ⟶ B} (φ : SchemeHomOver g f) :
    schemeHomOverComp φ (schemeHomOverId f) = φ := by
  unfold schemeHomOverComp schemeHomOverId
  rw [schemeHomOverToOverHom_overHomToSchemeHomOver, Category.comp_id,
    overHomToSchemeHomOver_schemeHomOverToOverHom]

/-- Any monomorphism admits at most one factorization of a point. -/
theorem subsingleton_schemeHomOver_of_mono (g : Y ⟶ B) (f : X ⟶ B) [Mono f] :
    Subsingleton (SchemeHomOver g f) :=
  ⟨fun a b => Subtype.ext ((cancel_mono f).mp (a.property.trans b.property.symm))⟩

theorem subsingleton_schemeHomOver_of_isIso (g : Y ⟶ B) (f : X ⟶ B)
    [IsIso f] : Subsingleton (SchemeHomOver g f) :=
  subsingleton_schemeHomOver_of_mono g f

theorem nonempty_schemeHomOver_of_isIso (g : Y ⟶ B) (f : X ⟶ B)
    [IsIso f] : Nonempty (SchemeHomOver g f) :=
  ⟨⟨g ≫ inv f, by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩

end NeronModelInfra

namespace GoodReductionJacobian

open NeronModelInfra

/-- Composition over the common base. -/
def schemeHomOverComp {B T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {f : A ⟶ B}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) : SchemeHomOver t' f :=
  NeronModelInfra.schemeHomOverComp ⟨ψ, hψ⟩ x

@[simp]
theorem schemeHomOverComp_coe {B T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {f : A ⟶ B}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    (schemeHomOverComp ψ hψ x).val = ψ ≫ x.val :=
  rfl

end GoodReductionJacobian
