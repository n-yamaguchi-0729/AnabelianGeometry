/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.ConstantExtension.BaseGeneration
public import Nyll.SchemeTheory.FunctionFields.OpenChartGenericPoints
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # The same generic points in the original and geometric cusp charts -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits AlgebraicCurves.Models.Proofs
open CurveModel_exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
open AlgebraicCurve.CurveModel.ModelIndepSol

namespace AnabelianGeometry.CuspidalInertia

universe u

/-- Adjoining only algebraic constants to an original function field gives
an algebraic extension of that original field. -/
theorem algebraic_of_constantCompositum
    (k κ F L : Type u) [Field k] [Field κ] [Field F] [Field L]
    [Algebra k κ] [Algebra k F] [Algebra k L] [Algebra κ L] [Algebra F L]
    [IsScalarTower k κ L] [IsScalarTower k F L] [Algebra.IsAlgebraic k κ]
    (hgen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤) :
    Algebra.IsAlgebraic F L := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin κ (Set.range (algebraMap F L)) :=
    hgen.symm ▸ IntermediateField.mem_top
  apply mem_algebraicClosure_iff.mp
  let S := algebraicClosure F L
  refine IntermediateField.adjoin_induction κ
    (motive := fun y _ => y ∈ S) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, rfl⟩
    exact S.algebraMap_mem y
  · intro a
    apply mem_algebraicClosure_iff.mpr
    have hk : IsAlgebraic k (algebraMap κ L a) :=
      (isAlgebraic_algebraMap_iff (algebraMap κ L).injective).mpr
        (Algebra.IsAlgebraic.isAlgebraic a)
    exact IsAlgebraic.tower_top F hk
  · intro x y _ _ hx hy
    exact S.add_mem hx hy
  · intro x _ hx
    exact S.inv_mem hx
  · intro x y _ _ hx hy
    exact S.mul_mem hx hy

end AnabelianGeometry.CuspidalInertia

namespace AlgebraicCurve.CurveModel

universe u

variable {k κ L : Type u} [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra κ L]
  {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of k)) (M : CurveModel κ L)
  (e : M.C ≅ pullback c (specMap k κ))

private theorem constantBaseEmbedding_proper_generic :
    M.C.functionFieldChartPoint M.ffEquiv ≫ e.hom ≫ pullback.fst c (specMap k κ) =
      Spec.map (CommRingCat.ofHom (M.constantBaseEmbedding c e)) ≫
        C.functionFieldChartPoint (RingEquiv.refl C.functionField) := by
  let p := e.hom ≫ pullback.fst c (specMap k κ)
  let hp := M.constantProjection_generic c e
  let a := FunctionFieldPull.pull p hp
  have ha : Spec.map a ≫ C.fromSpecStalk (genericPoint C) =
      M.C.fromSpecStalk (genericPoint M.C) ≫ p := by
    change Spec.map (FunctionFieldPull.pull p hp) ≫ C.fromSpecStalk (genericPoint C) = _
    rw [FunctionFieldPull.pull, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hr : C.functionFieldChartPoint (RingEquiv.refl C.functionField) =
      C.fromSpecStalk (genericPoint C) := by
    change Spec.map (𝟙 (CommRingCat.of C.functionField)) ≫
      C.fromSpecStalk (genericPoint C) = _
    rw [Spec.map_id, Category.id_comp]
  rw [hr]
  change (Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
      M.C.fromSpecStalk (genericPoint M.C)) ≫ p = _
  rw [Category.assoc, ← ha, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- The native function-field embedding makes the actual arithmetic and
geometric generic charts commute in the common ambient field. The same
embedding and the new constants generate the geometric function field. -/
theorem constantBaseEmbedding_openChart_ambient
    {U Y : Scheme.{u}} [IsIntegral U] [IsIntegral Y]
    (i : U ⟶ C) [IsOpenImmersion i] (j : Y ⟶ M.C) [IsOpenImmersion j] (f : Y ⟶ U)
    (hproj : j ≫ e.hom ≫ pullback.fst c (specMap k κ) = f ≫ i)
    (he : e.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (Ω : Type u) [Field Ω] [Algebra L Ω] :
    let F := C.functionField
    let : Algebra F L := (M.constantBaseEmbedding c e).toAlgebra
    let : Algebra F Ω := ((algebraMap L Ω).comp (algebraMap F L)).toAlgebra
    let jgeom := Y.functionFieldChartPoint
      (M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion)
    let jarith := U.functionFieldChartPoint
      ((RingEquiv.refl F).trans i.functionFieldRingEquivOfIsOpenImmersion)
    (ξ L Ω ≫ jgeom) ≫ f = ξ F Ω ≫ jarith ∧
      IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤ := by
  intro F aL aΩ jgeom jarith
  have hi : jarith ≫ i = C.functionFieldChartPoint (RingEquiv.refl C.functionField) := by
    exact Scheme.functionFieldChartPoint_comp_openImmersion (RingEquiv.refl C.functionField) i
  have hj : jgeom ≫ j = M.C.functionFieldChartPoint M.ffEquiv :=
    Scheme.functionFieldChartPoint_comp_openImmersion M.ffEquiv j
  have hchart : jgeom ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F L)) ≫ jarith := by
    apply (cancel_mono i).mp
    rw [Category.assoc, ← hproj, ← Category.assoc, hj, Category.assoc, hi]
    exact M.constantBaseEmbedding_proper_generic c e
  refine ⟨?_, M.adjoin_constantBaseEmbedding_eq_top c e he⟩
  rw [Category.assoc, hchart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end AlgebraicCurve.CurveModel
