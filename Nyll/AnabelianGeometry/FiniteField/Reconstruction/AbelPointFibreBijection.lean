/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointFibreChart

/-! # Rational points in a finite chart -/

public section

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

include hu hv in
theorem chart_coordinates_spec (x : Points s f y) :
    let := algebraOfHom s (f ⁻¹ᵁ U)
    SquareZero.spectrumMap (chart_coordinates s f y hu hv hy x).val ≫ hv.fromSpec = x.val.val :=
  hv.fromSpec_coordinates _ _

/-- Affine coordinates identify all the rational points of the given fibre. -/
theorem chart_bijective (hf : f ≫ t = s) :
    Function.Bijective (chart_coordinates s f y hu hv hy) := by
  let := algebraOfHom t U
  let := algebraOfHom s (f ⁻¹ᵁ U)
  let := (f.app U).hom.toAlgebra
  constructor
  · intro x z e
    apply Subtype.ext
    apply Subtype.ext
    rw [← chart_coordinates_spec s f y hu hv hy x, ← chart_coordinates_spec s f y hu hv hy z, e]
  · intro a
    let g := SquareZero.spectrumMap a.val ≫ hv.fromSpec
    have hi : specMap K K = 𝟙 _ := Spec.map_id _
    have hg : g ≫ f = y.val := by
      have he := (coordinate_condition s f y hu hv hy a.val).mp a.property
      rw [hi, Category.id_comp] at he
      exact he
    have hb : g ≫ s = 𝟙 _ := by rw [← hf, ← Category.assoc, hg, y.property]
    let x : Points s f y := ⟨⟨g, hb⟩, hg⟩
    refine ⟨x, Subtype.ext ?_⟩
    have he : SquareZero.spectrumMap (chart_coordinates s f y hu hv hy x).val =
        SquareZero.spectrumMap a.val :=
      (cancel_mono hv.fromSpec).mp (chart_coordinates_spec s f y hu hv hy x)
    exact AlgHom.ext fun z => ConcreteCategory.congr_hom (Spec.map_injective he) z

end AlgebraicGeometry.PointFibre
