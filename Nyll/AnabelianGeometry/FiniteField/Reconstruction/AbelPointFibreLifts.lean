/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointFibreChart

/-! # Vertical tangent vectors and lifts of points in the affine fibre -/

@[expose] public noncomputable section

open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry.PointFibre

open Scheme.TwoAffineOpenCover RelPicard

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K]
  (s : X ⟶ Spec (.of K)) {t : Y ⟶ Spec (.of K)}
  (f : X ⟶ Y) (y : SchemeHomOver (𝟙 (Spec (.of K))) t)
  {U : Y.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen (f ⁻¹ᵁ U))
  (hy : ⊤ ≤ y.val ⁻¹ᵁ U)

local notation "π" => affineMarkedSectionEvaluation t y.val y.property U hy

open Algebra.FiniteFibre (Lifts)

/-- Algebra lifts at the affine point determined by a rational point. -/
abbrev ChartLifts (x : Points s f y) : Type u := by
  let := algebraOfHom t U
  let := algebraOfHom s (f ⁻¹ᵁ U)
  let := (f.app U).hom.toAlgebra
  exact Lifts (chart_coordinates s f y hu hv hy x)

/-- A tangent vector in the kernel gives an algebra lift over the same base point. -/
def vertical_coordinates (x : Points s f y) (v : TangentPoints s x.val.val K)
    (h : v.val ≫ f = SquareZero.toBase K K ≫ (x.val.val ≫ f)) :
    ChartLifts s f y hu hv hy x := by
  let := algebraOfHom t U
  let := algebraOfHom s (f ⁻¹ᵁ U)
  let := (f.app U).hom.toAlgebra
  let hx := point_inside s f y hy x
  let z := tangentCoordinates x.val hv hx v
  refine ⟨⟨z.val, (coordinate_condition s f y hu hv hy z.val).mpr ?_⟩, AlgHom.ext z.property⟩
  change (SquareZero.spectrumMap (tangentCoordinates x.val hv hx v).val ≫ hv.fromSpec) ≫ f = _
  rw [tangentCoordinates_spec, h, x.property]
  rfl

/-- Every lift in the fibre is represented by a vertical tangent vector. -/
theorem exists_vertical (x : Points s f y) (a : ChartLifts s f y hu hv hy x) :
    ∃ (v : TangentPoints s x.val.val K)
      (h : v.val ≫ f = SquareZero.toBase K K ≫ (x.val.val ≫ f)),
      vertical_coordinates s f y hu hv hy x v h = a := by
  let := algebraOfHom t U
  let := algebraOfHom s (f ⁻¹ᵁ U)
  let := (f.app U).hom.toAlgebra
  let hx := point_inside s f y hy x
  let z : AffineLifts (chart_coordinates s f y hu hv hy x).val :=
    ⟨a.val.val, fun b => DFunLike.congr_fun a.property b⟩
  obtain ⟨v, hvz⟩ := (tangentCoordinates_bijective x.val hv hx).2 z
  have h : v.val ≫ f = SquareZero.toBase K K ≫ (x.val.val ≫ f) := by
    rw [← tangentCoordinates_spec x.val hv hx v, hvz, x.property]
    exact (coordinate_condition s f y hu hv hy a.val.val).mp a.val.property
  have he := congrArg Subtype.val hvz
  exact ⟨v, h, Subtype.ext (Subtype.ext he)⟩

theorem lifts_subsingleton_iff (x : Points s f y) :
    Subsingleton (ChartLifts s f y hu hv hy x) ↔
      ∀ v : TangentPoints s x.val.val K, v.val ≫ f = SquareZero.toBase K K ≫ (x.val.val ≫ f) →
        v.val = SquareZero.toBase K K ≫ x.val.val := by
  let := algebraOfHom t U
  let := algebraOfHom s (f ⁻¹ᵁ U)
  let := (f.app U).hom.toAlgebra
  constructor
  · intro h v hvf
    have he := h.elim (vertical_coordinates s f y hu hv hy x v hvf)
      (vertical_coordinates s f y hu hv hy x (tangentConstant x.val) (Category.assoc _ _ _))
    have ht : v = tangentConstant x.val :=
      (tangentCoordinates_bijective x.val hv (point_inside s f y hy x)).1
        (Subtype.ext (congrArg (fun z => z.val.val) he))
    rw [ht]
    rfl
  · intro hk
    refine ⟨fun a b => ?_⟩
    obtain ⟨v, hvf, rfl⟩ := exists_vertical s f y hu hv hy x a
    obtain ⟨w, hwf, rfl⟩ := exists_vertical s f y hu hv hy x b
    have he : v = w := TangentPoints.ext ((hk v hvf).trans (hk w hwf).symm)
    subst w
    rfl

end AlgebraicGeometry.PointFibre
