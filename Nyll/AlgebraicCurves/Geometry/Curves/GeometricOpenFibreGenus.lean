/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-!
# Genus read from an arbitrary geometric open fibre

The base-change squares alone determine the inclusion of the geometric
open. Its function-field equivalence respects the actual coefficient
maps, even for an extension larger than an algebraic closure.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

namespace AlgebraicGeometry.SmoothProperCurve

universe u

/-- Restriction to an open fibre preserves the function-field genus. -/
theorem genusFF_eq_of_open_fibre
    {L : Type u} [Field L] {B X C D W : Scheme.{u}}
    [IsIntegral D] [IsIntegral W] {b : Spec (.of L) ⟶ B} {c : C ⟶ B}
    (i : X ⟶ C) [IsOpenImmersion i] {p : D ⟶ C} {a : W ⟶ X}
    {d : D ⟶ Spec (.of L)} {w : W ⟶ Spec (.of L)}
    (h : IsPullback d p b c) (h' : IsPullback w a b (i ≫ c)) :
    let _ : Algebra L D.functionField := (baseToFunctionField d).toAlgebra
    let _ : Algebra L W.functionField := (baseToFunctionField w).toAlgebra
    genusFF L D.functionField = genusFF L W.functionField := by
  let j := h.lift w (a ≫ i) (by rw [h'.w, Category.assoc])
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (h'.of_right' h).flip inferInstance
  have hj : j ≫ d = w := h.lift_fst _ _ _
  intro algD algW
  let e : D.functionField ≃ₐ[L] W.functionField :=
    AlgEquiv.ofCommutes j.functionFieldRingEquivOfIsOpenImmersion
      fun z =>
        (Scheme.Hom.functionFieldMap_baseToFunctionField d j
          j.denseRange_of_isOpenImmersion z).trans
          (congrArg (fun f => baseToFunctionField f z) hj)
  exact genusFF_eq_of_algEquiv e

/-- The geometric genus of the given proper compactification can be
computed directly on any presentation of its geometric open fibre. -/
theorem geometricGenus_eq_genusFF_of_open_fibre
    (k L : Type u) [Field k] [Field L] [Algebra k L] [IsAlgClosed L]
    {C X W : Scheme.{u}} [IsIntegral C] [IsIntegral W]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : X ⟶ C) [IsOpenImmersion i]
    {w : W ⟶ Spec (.of L)} {a : W ⟶ X}
    (h : IsPullback w a (Spec.algebraMap k L) (i ≫ c)) :
    let _ : Algebra L W.functionField := (baseToFunctionField w).toAlgebra
    geometricGenus k c = genusFF L W.functionField :=
  (geometricGenus_eq_genusFF_baseChange k c L).trans
    (genusFF_eq_of_open_fibre i (IsPullback.of_hasPullback c (Spec.algebraMap k L)).flip h)

end AlgebraicGeometry.SmoothProperCurve
