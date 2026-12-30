/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentSupport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelParameterVelocity
public import Nyll.SchemeTheory.Morphisms.MarkedAffineSectionEvaluation
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.IsAffineOpenEqAppLEEqAppLEEq

/-! # Reading tangent vectors in affine coordinates -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  (x : SchemeHomOver (𝟙 (Spec (.of K))) c) {U : C.Opens}
  (hu : IsAffineOpen U) (hx : ⊤ ≤ x.val ⁻¹ᵁ U)

local notation "π" => affineMarkedSectionEvaluation c x.val x.property U hx

/-- In affine coordinates the scheme tangent vector is an actual algebra lift. -/
def tangentCoordinates (v : TangentPoints c x.val K) :
    let := algebraOfHom c U
    AffineLifts π := by
  intro base
  let a := v.val.appLE U ⊤ (tangent_inside v hx) ≫ (Scheme.ΓSpecIso (.of (DualNumber K))).hom
  have ha : Spec.map a ≫ hu.fromSpec = v.val := hu.fromSpec_coordinates _ _
  have hs : CommRingCat.ofHom (algebraMap K Γ(C, U)) ≫ a =
      CommRingCat.ofHom (algebraMap K (DualNumber K)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, specMap_algebraMap_eq_fromSpec_comp c hu, ← Category.assoc, ha]
    exact v.property.1
  have hr : a ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
      CommRingCat.ofHom (π).toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono hu.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, ha]
    exact v.property.2.trans (hu.fromSpec_coordinates x.val hx).symm
  exact ⟨{ a.hom with commutes' := fun z => ConcreteCategory.congr_hom hs z },
    fun z => ConcreteCategory.congr_hom hr z⟩

theorem tangentCoordinates_apply (v : TangentPoints c x.val K) (a : Γ(C, U)) :
    (tangentCoordinates x hu hx v).val a =
      (v.val.appLE U ⊤ (tangent_inside v hx) ≫ (Scheme.ΓSpecIso (.of (DualNumber K))).hom) a :=
  rfl

theorem tangentCoordinates_spec (v : TangentPoints c x.val K) :
    let := algebraOfHom c U
    SquareZero.spectrumMap (tangentCoordinates x hu hx v).val ≫ hu.fromSpec = v.val :=
  hu.fromSpec_coordinates _ _

/-- Constant vectors have zero velocity on every section. -/
theorem tangentCoordinates_constant (a : Γ(C, U)) :
    ((tangentCoordinates x hu hx (tangentConstant x)).val a).snd = 0 := by
  let := algebraOfHom c U
  let y := (tangentCoordinates x hu hx (tangentConstant x)).val
  have he : CommRingCat.ofHom y.toRingHom =
      CommRingCat.ofHom (π).toRingHom ≫ CommRingCat.ofHom (algebraMap K (DualNumber K)) := by
    apply Spec.map_injective
    apply (cancel_mono hu.fromSpec).mp
    rw [Spec.map_comp, Category.assoc]
    exact (tangentCoordinates_spec x hu hx (tangentConstant x)).trans
      (congrArg (SquareZero.toBase K K ≫ ·) (hu.fromSpec_coordinates x.val hx)).symm
  have h : y a = algebraMap K (DualNumber K) (π a) := ConcreteCategory.congr_hom he a
  exact (congrArg TrivSqZeroExt.snd h).trans rfl

end AlgebraicGeometry.RelPicard
