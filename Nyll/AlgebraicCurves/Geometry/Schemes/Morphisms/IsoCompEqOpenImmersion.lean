/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.CompEqOpenImmersion
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.ValuationRingStalkSmoothOfRelativeDimensionOne
public import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts

import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # A common open determines the isomorphism of proper smooth curves -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_exists_iso_comp_eq_of_isOpenImmersion_of_isProper.ProperCurveExtension

variable {K : Type u} [Field K]

theorem isSeparated_of_isSeparated_over {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K))
    [IsSeparated g] : Y.IsSeparated := by
  constructor
  rw [← terminal.comp_from g]
  infer_instance

theorem isDominant_ι {X : Scheme.{u}} [IrreducibleSpace X] (U : X.Opens)
    (hU : (U : Set X).Nonempty) : IsDominant U.ι := by
  have : Nonempty (U : Scheme.{u}) := ⟨⟨_, hU.some_mem⟩⟩
  exact ⟨U.ι.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace U.ι⟩

variable {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
  [IsIntegral X] [IsProper sY] (hval : ∀ x : X, ValuationRing (X.presheaf.stalk x))
  (f : X.PartialMap Y) (hf : f.hom ≫ sY = f.domain.ι ≫ sX)

include hval hf in
theorem domain_eq_top : f.toRationalMap.domain = ⊤ :=
  f.domain_eq_top_of_valuation_complement sX sY hf (fun x _ => hval x)

/-- Extension along the open immersion. -/
noncomputable def extend : X ⟶ Y :=
  (f.exists_extension_of_valuation_complement sX sY hf (fun x _ => hval x)).choose

theorem extend_over : extend sX sY hval f hf ≫ sY = sX :=
  (f.exists_extension_of_valuation_complement sX sY hf (fun x _ => hval x)).choose_spec.1

theorem ι_extend : f.domain.ι ≫ extend sX sY hval f hf = f.hom :=
  (f.exists_extension_of_valuation_complement sX sY hf (fun x _ => hval x)).choose_spec.2

end Scheme_exists_iso_comp_eq_of_isOpenImmersion_of_isProper.ProperCurveExtension
end AlgebraicCurves.Geometry.Schemes.Proofs

namespace AlgebraicGeometry

theorem Scheme.exists_iso_comp_eq_of_isOpenImmersion_of_isProper {K : Type
  u} [Field K] {C C' : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) (c' : C' ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    [IsIntegral C'] [IsProper c'] [Smooth c']
    (U : C.Opens) (hU : (U : Set C).Nonempty)
    (j : (U : Scheme.{u}) ⟶ C') [IsOpenImmersion j] (hj : j ≫ c' = U.ι ≫ c) :
    ∃ e : C ≅ C', e.hom ≫ c' = c ∧ U.ι ≫ e.hom = j := by
  have : Nonempty (U : Scheme.{u}) := ⟨⟨_, hU.some_mem⟩⟩
  have : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  have : SmoothOfRelativeDimension 1 c' := by
    apply
      SmoothRelativeDimensionConstancy.smoothOfRelativeDimension_of_irreducible_of_isOpenImmersion
      c' 1 j
    rw [hj]
    exact (inferInstance : SmoothOfRelativeDimension (0 + 1) (U.ι ≫ c))
  obtain ⟨g, hg, ug⟩ := exists_extension_of_open_valuation_complement c c' U.ι j hj
    (fun x _ => valuationRing_stalk_of_smoothOfRelativeDimension_one c x)
  obtain ⟨r, hr, jr⟩ := exists_extension_of_open_valuation_complement c' c j U.ι hj.symm
    (fun x _ => valuationRing_stalk_of_smoothOfRelativeDimension_one c' x)
  have : IsDominant U.ι := U.ι.isDominant_of_isOpenImmersion
  have : IsDominant j := j.isDominant_of_isOpenImmersion
  refine ⟨⟨g, r, ?_, ?_⟩, hg, ug⟩
  · refine ext_of_isDominant_of_isSeparated c ?_ U.ι ?_
    · rw [Category.assoc, hr, hg, Category.id_comp]
    · rw [← Category.assoc, ug, jr, Category.comp_id]
  · refine ext_of_isDominant_of_isSeparated c' ?_ j ?_
    · rw [Category.assoc, hg, hr, Category.id_comp]
    · rw [← Category.assoc, jr, ug, Category.comp_id]

end AlgebraicGeometry
