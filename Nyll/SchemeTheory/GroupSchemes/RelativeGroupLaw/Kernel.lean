/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks

public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-! # Powers and the inverse image of the unit

Restriction is a group homomorphism. Consequently the power maps are natural,
and restricting their value on the universal point computes them everywhere.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- The power operation in the group attached to a test scheme. -/
def nsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (x : SchemeHomOver t f) : SchemeHomOver t f :=
  let _ := G.pointGroup t
  NPow.npow n x

@[simp]
theorem nsmul_zero (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.nsmul t 0 x = G.one t :=
  rfl

@[simp]
theorem nsmul_succ (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    G.nsmul t (n + 1) x = G.mul t (G.nsmul t n x) x :=
  rfl

theorem nsmul_one_apply (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.nsmul t 1 x = x := by
  let _ := G.pointGroup t
  exact pow_one x

theorem nsmul_unit (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) :
    G.nsmul t n (G.one t) = G.one t := by
  let _ := G.pointGroup t
  exact one_pow n

theorem nsmul_natural (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (n : ℕ) (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (G.nsmul t n x) = G.nsmul t' n (schemeHomOverComp ψ hψ x) := by
  let _ := G.pointGroup t
  let _ := G.pointGroup t'
  exact map_pow (G.restrictionHom t t' ψ hψ) x n

/-- The inverse image of the identity under the power map. -/
def torsionSubset (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) : Set (SchemeHomOver t f) :=
  G.nsmul t n ⁻¹' {G.one t}

/-- A point lying over the identity under the power map. -/
def IsTorsionPoint (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) : Prop :=
  G.nsmul t n x = G.one t

theorem isTorsionPoint_def (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    G.IsTorsionPoint t n x ↔ G.nsmul t n x = G.one t :=
  Iff.rfl

@[simp]
theorem mem_torsionSubset (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    x ∈ G.torsionSubset t n ↔ G.IsTorsionPoint t n x :=
  Iff.rfl

theorem isTorsionPoint_unit (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) :
    G.IsTorsionPoint t n (G.one t) :=
  (G.isTorsionPoint_def t n _).mpr (G.nsmul_unit t n)

theorem isTorsionPoint_one_iff (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.IsTorsionPoint t 1 x ↔ x = G.one t := by
  rw [G.isTorsionPoint_def, G.nsmul_one_apply]

theorem mapsTo_torsionSubset_schemeHomOverComp (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (n : ℕ) :
    Set.MapsTo (schemeHomOverComp ψ hψ) (G.torsionSubset t n) (G.torsionSubset t' n) :=
  fun x hx => (G.nsmul_natural t t' ψ hψ n x).symm.trans
    ((congrArg (schemeHomOverComp ψ hψ) (show G.nsmul t n x = G.one t from hx)).trans
      (G.one_natural t t' ψ hψ))

theorem isTorsionPoint_schemeHomOverComp (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (n : ℕ) {x : SchemeHomOver t f}
    (hx : G.IsTorsionPoint t n x) :
    G.IsTorsionPoint t' n (schemeHomOverComp ψ hψ x) :=
  G.mapsTo_torsionSubset_schemeHomOverComp t t' ψ hψ n hx

/-- The universal point of the represented functor. -/
abbrev idPoint : SchemeHomOver f f :=
  schemeHomOverId f

/-- Evaluation of the pointwise power operation at the universal point. -/
def schemeNsmul (G : RelativeGroupLaw R f) (n : ℕ) : A ⟶ A :=
  (schemeHomOverToOverHom (G.nsmul f n idPoint)).left

theorem schemeNsmul_over (G : RelativeGroupLaw R f) (n : ℕ) :
    G.schemeNsmul n ≫ f = f :=
  Over.w (schemeHomOverToOverHom (G.nsmul f n idPoint))

theorem nsmul_point_coe (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} (n : ℕ) (x : SchemeHomOver t f) :
    (G.nsmul t n x).val = x.val ≫ G.schemeNsmul n := by
  let _ := G.pointGroup f
  let _ := G.pointGroup t
  have ev : G.pointEvalHom x (idPoint (f := f)) = x := schemeHomOverComp_id_right x
  have eq := map_pow (G.pointEvalHom x) (idPoint (f := f)) n
  rw [ev] at eq
  exact congrArg Subtype.val eq.symm

/-- Pull back an arbitrary arrow to the unit section. -/
abbrev unitInverseImage (G : RelativeGroupLaw R f) {X : Scheme.{u}} (q : X ⟶ A) :=
  (Over.pullback (G.one (𝟙 (Spec (CommRingCat.of R)))).val).obj (Over.mk q)

/-- Apply the unit inverse image construction to the multiplication arrow. -/
abbrev schemeKer (G : RelativeGroupLaw R f) (n : ℕ) : Scheme.{u} :=
  (G.unitInverseImage (G.schemeNsmul n)).left

/-- Structure morphism of the kernel of multiplication by a natural number. -/
abbrev schemeKerStr (G : RelativeGroupLaw R f) (n : ℕ) :
    G.schemeKer n ⟶ Spec (CommRingCat.of R) :=
  (G.unitInverseImage (G.schemeNsmul n)).hom

section PointEvaluationPowers

variable (L : RelativeGroupLaw R f)

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

theorem pointGroup_pow_eq_nsmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t f)
    (n : ℕ) :
    let _ : Group (SchemeHomOver t f) := L.pointGroup t; x ^ n = L.nsmul t n x :=
  rfl

theorem pointEval_idPoint {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f)
    :
    x ⊚ (RelativeGroupLaw.idPoint (f := f)) = x :=
  NeronModelInfra.schemeHomOverComp_id_right x

end PointEvaluationPowers

end RelativeGroupLaw

end GoodReductionJacobian
