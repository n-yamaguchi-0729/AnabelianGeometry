/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Group.Hom.Defs
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Groups on representable functors

A natural family of groups on triangles determines a relative group law.
The converse uses the left group axioms. Precomposition then preserves
all the operations, including powers and inverses.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian

/-- Group operations on triangles with a fixed target, natural in the source. -/
structure RelativeGroupLaw (R : Type u) [CommRing R] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) where
  /-- Multiply two points over the same test scheme. -/
  mul {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    SchemeHomOver t f → SchemeHomOver t f → SchemeHomOver t f
  /-- The identity point over a test scheme. -/
  one {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) : SchemeHomOver t f
  /-- Invert a point over a test scheme. -/
  inv {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) : SchemeHomOver t f → SchemeHomOver t f
  /-- Pointwise multiplication is associative. -/
  mul_assoc {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y z : SchemeHomOver t f) :
    mul t (mul t x y) z = mul t x (mul t y z)
  /-- The identity acts trivially on the left. -/
  one_mul {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) : mul t (one t) x = x
  /-- The identity acts trivially on the right. -/
  mul_one {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) : mul t x (one t) = x
  /-- Left multiplication by the inverse cancels a point. -/
  inv_mul_cancel {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t f) :
    mul t (inv t x) x = one t
  /-- Multiplication commutes with change of test scheme. -/
  mul_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (.of R)) (t' : T' ⟶ Spec (.of R))
      (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x y : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (mul t x y) =
      mul t' (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y)

namespace RelativeGroupLaw

/-- Build a law using only the naturality of the multiplication on a family of groups. -/
def ofPointGroups {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (.of R)}
    (H : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of R)), Group (SchemeHomOver t f))
    (natural : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (.of R)) (t' : T' ⟶ Spec (.of R))
      (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x y : SchemeHomOver t f),
      let _ := H T t
      let _ := H T' t'
      schemeHomOverComp ψ hψ (x * y) = schemeHomOverComp ψ hψ x * schemeHomOverComp ψ hψ y) :
    RelativeGroupLaw R f where
  mul t x y := let _ := H _ t; x * y
  one t := let _ := H _ t; 1
  inv t x := let _ := H _ t; x⁻¹
  mul_assoc t x y z := let _ := H _ t; _root_.mul_assoc x y z
  one_mul t x := let _ := H _ t; _root_.one_mul x
  mul_one t x := let _ := H _ t; _root_.mul_one x
  inv_mul_cancel t x := let _ := H _ t; _root_.inv_mul_cancel x
  mul_natural := natural

/-- Symmetry of the binary operation at all tests. -/
def IsCommutative {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)), ∀ x y, G.mul t x y = G.mul t y x

theorem IsCommutative.mul_comm {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} {G : RelativeGroupLaw R f} (hc : G.IsCommutative)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f) :
    G.mul t x y = G.mul t y x :=
  hc t x y

/-- Recover the group from the indicated operations and the left axioms. -/
@[reducible]
def pointGroup {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Group (SchemeHomOver t f) :=
  let : Mul (SchemeHomOver t f) := ⟨G.mul t⟩
  let : Inv (SchemeHomOver t f) := ⟨G.inv t⟩
  let : One (SchemeHomOver t f) := ⟨G.one t⟩
  Group.ofLeftAxioms (G.mul_assoc t) (G.one_mul t) (G.inv_mul_cancel t)

theorem mul_inv_cancel {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.mul t x (G.inv t x) = G.one t := by
  let : Group (SchemeHomOver t f) := G.pointGroup t
  exact _root_.mul_inv_cancel x

/-- Precomposition is a group homomorphism on test points. -/
def restrictionHom {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    let _ := G.pointGroup t
    let _ := G.pointGroup t'
    SchemeHomOver t f →* SchemeHomOver t' f :=
  let _ := G.pointGroup t
  let _ := G.pointGroup t'
  MonoidHom.mk' (schemeHomOverComp ψ hψ) (G.mul_natural t t' ψ hψ)

theorem one_natural {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    schemeHomOverComp ψ hψ (G.one t) = G.one t' := by
  let _ := G.pointGroup t
  let _ := G.pointGroup t'
  exact map_one (G.restrictionHom t t' ψ hψ)

theorem inv_natural {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (G.inv t x) = G.inv t' (schemeHomOverComp ψ hψ x) := by
  let _ := G.pointGroup t
  let _ := G.pointGroup t'
  exact map_inv (G.restrictionHom t t' ψ hψ) x

theorem mul_castBase {R : Type u} [CommRing R] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {s s' : T ⟶ Spec (CommRingCat.of R)} (e : s = s')
    (a b : SchemeHomOver s f) :
    G.mul s' (SchemeHomOver.castBase e a) (SchemeHomOver.castBase e b) =
      SchemeHomOver.castBase e (G.mul s a b) := by
  cases e
  rfl

theorem one_castBase {R : Type u} [CommRing R] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {s s' : T ⟶ Spec (CommRingCat.of R)} (e : s = s') :
    SchemeHomOver.castBase e (G.one s) = G.one s' := by
  cases e
  rfl

section PointEvaluation

variable {R : Type u} [CommRing R] {A : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

/-- Evaluation is restriction along the evaluating point. -/
def pointEvalHom {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (z : SchemeHomOver t f) :
    let _ : Group (SchemeHomOver f f) := L.pointGroup f
    let _ : Group (SchemeHomOver t f) := L.pointGroup t
    SchemeHomOver f f →* SchemeHomOver t f :=
  L.restrictionHom f t z.val z.property

theorem pointEval_mul {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (z : SchemeHomOver t f)
    (β δ : SchemeHomOver f f) :
    z ⊚ (L.mul f β δ) = L.mul t (z ⊚ β) (z ⊚ δ) := by
  let _ := L.pointGroup f
  let _ := L.pointGroup t
  exact map_mul (L.pointEvalHom z) β δ

theorem pointEval_one {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (z : SchemeHomOver t f) :
    z ⊚ (L.one f) = L.one t := by
  let _ := L.pointGroup f
  let _ := L.pointGroup t
  exact map_one (L.pointEvalHom z)

end PointEvaluation

end RelativeGroupLaw

/-- There is a unique triangle from any test to the terminal object of the slice. -/
@[instance_reducible]
def terminalPointGroup {R : Type u} [CommRing R] {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    Group (SchemeHomOver t (𝟙 _)) :=
  have := subsingleton_schemeHomOver_of_isIso t (𝟙 _)
  let : Mul (SchemeHomOver t (𝟙 _)) := ⟨fun x _ => x⟩
  let : Inv (SchemeHomOver t (𝟙 _)) := ⟨id⟩
  let : One (SchemeHomOver t (𝟙 _)) := ⟨⟨t, Category.comp_id _⟩⟩
  Group.ofLeftAxioms (fun _ _ _ => rfl) (fun _ => Subsingleton.elim _ _)
    (fun _ => Subsingleton.elim _ _)

/-- The trivial group law on the base. -/
def trivialRelativeGroupLaw (R : Type u) [CommRing R] :
    RelativeGroupLaw R (𝟙 (Spec (CommRingCat.of R))) :=
  RelativeGroupLaw.ofPointGroups (fun _ t => terminalPointGroup t) (fun _ _ _ _ _ _ => rfl)

theorem relativeGroupLaw_pointwise_eq_of_isIso {R : Type u} [CommRing R] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) [IsIso f]
    (G G' : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f) :
    G.mul t x y = G'.mul t x y ∧ G.one t = G'.one t ∧ G.inv t x = G'.inv t x :=
  have := subsingleton_schemeHomOver_of_isIso t f
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end GoodReductionJacobian
