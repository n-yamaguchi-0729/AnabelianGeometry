/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Basic
public import Mathlib.Algebra.Group.Equiv.Defs

/-! # Pointed objects over the base and their groups of points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian

/-- A pointed scheme over the base designated as the relative Picard variety. -/
structure RelativePic0Designation (R : Type u) [CommRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) where
  /-- The underlying scheme over the base. -/
  carrier : Over (Spec (.of R))
  /-- The chosen base section. -/
  origin : Over.mk (𝟙 (Spec (.of R))) ⟶ carrier

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}

namespace RelativePic0Designation

variable (D : RelativePic0Designation R c)

/-- Underlying scheme. -/
abbrev P : Scheme.{u} := D.carrier.left

/-- Structure morphism. -/
abbrev toBase : D.P ⟶ Spec (.of R) := D.carrier.hom

/-- The section specifying the origin. -/
abbrev zeroSection : Spec (.of R) ⟶ D.P := D.origin.left

theorem zeroSection_toBase : D.zeroSection ≫ D.toBase = 𝟙 _ := Over.w D.origin

/-- Designate a scheme with a given section. -/
def ofSection {Y : Scheme.{u}} (p : Y ⟶ Spec (.of R)) (z : SchemeHomOver (𝟙 _) p) :
    RelativePic0Designation R c :=
  ⟨Over.mk p, schemeHomOverToOverHom z⟩

end RelativePic0Designation

/-- The base scheme with its identity section. -/
def trivialPic0Designation (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) :
    RelativePic0Designation R c :=
  ⟨Over.mk (𝟙 _), 𝟙 _⟩

/-- Identification of an abstract group with points of the designated scheme. -/
structure AvatarSchemeBridge (A : Type*) [AddCommGroup A] (D : RelativePic0Designation R c)
    (L : RelativeGroupLaw R D.toBase) {T : Scheme.{u}} (σ : T ⟶ Spec (.of R)) where
  /-- Group isomorphism to the points over the test scheme. -/
  comparison :
    let _ := L.pointGroup σ
    Multiplicative A ≃* SchemeHomOver σ D.toBase
  /-- The group identity agrees with the designated section. -/
  origin : (L.one σ).val = σ ≫ D.zeroSection

namespace AvatarSchemeBridge

variable {A : Type*} [AddCommGroup A] {D : RelativePic0Designation R c}
  {L : RelativeGroupLaw R D.toBase} {T : Scheme.{u}} {σ : T ⟶ Spec (.of R)}
  (B : AvatarSchemeBridge A D L σ)

/-- Identify elements with sections over the test scheme. -/
def pts : A ≃ SchemeHomOver σ D.toBase :=
  let _ := L.pointGroup σ
  Multiplicative.ofAdd.trans B.comparison.toEquiv

include B in
theorem law_one_eq_pts_zero : L.one σ = B.pts 0 := by
  let _ := L.pointGroup σ
  exact (map_one B.comparison).symm

theorem pts_add (x y : A) : B.pts (x + y) = L.mul σ (B.pts x) (B.pts y) := by
  let _ := L.pointGroup σ
  exact map_mul B.comparison (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

theorem pts_zero : (B.pts 0).val = σ ≫ D.zeroSection :=
  (congrArg Subtype.val B.law_one_eq_pts_zero.symm).trans B.origin

end AvatarSchemeBridge

end GoodReductionJacobian

end
