/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.OpenChartGenericPoints
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective

/-! # Geometric properties of an isomorphic generic chart -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-- A generic chart obtained from a field isomorphism has the same geometric
properties as the original generic-point morphism. -/
theorem functionFieldChartPoint_isDominant_isPreimmersion_quasiCompact
    {F : Type u} [Field F] (X : Scheme.{u}) [IsIntegral X] (e : F ≃+* X.functionField) :
    IsDominant (X.functionFieldChartPoint e) ∧ IsPreimmersion (X.functionFieldChartPoint e) ∧
      QuasiCompact (X.functionFieldChartPoint e) := by
  let p := X.fromSpecStalk (genericPoint X)
  let g : Spec (.of F) ⟶ Spec X.functionField := Spec.map e.symm.toCommRingCatIso.hom
  let : IsIso g := inferInstanceAs (IsIso (Spec.map e.symm.toCommRingCatIso.hom))
  let : IsDominant p := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint X
  let : IsPreimmersion p := inferInstanceAs (IsPreimmersion (X.fromSpecStalk (genericPoint X)))
  have hd : IsDominant (g ≫ p) := inferInstance
  have hi : IsPreimmersion (g ≫ p) := inferInstance
  have hq : QuasiCompact (X.functionFieldChartPoint e) :=
    { isCompact_preimage := fun V _ _ =>
        (Set.toFinite (X.functionFieldChartPoint e ⁻¹' V)).isCompact }
  exact ⟨hd, hi, hq⟩

/-- Returning along the chart field isomorphism gives the original
generic-point morphism, with the canonical spectrum map. -/
theorem functionFieldChartPoint_cancel
    {F : Type u} [Field F] (X : Scheme.{u}) [IsIntegral X] (e : F ≃+* X.functionField) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.functionFieldChartPoint e =
      X.fromSpecStalk (genericPoint X) := by
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ X.fromSpecStalk (genericPoint X) = _
  rw [← Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom =
      𝟙 X.functionField := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact e.apply_symm_apply x
  have hm := congrArg (fun f : Spec X.functionField ⟶ Spec X.functionField =>
    f ≫ X.fromSpecStalk (genericPoint X)) (Spec.map_id X.functionField)
  rw [h]
  exact hm.trans (Category.id_comp _)

/-- The identity field chart is the original generic-point morphism. -/
theorem functionFieldChartPoint_refl (X : Scheme.{u}) [IsIntegral X] :
    X.functionFieldChartPoint (RingEquiv.refl X.functionField) =
      X.fromSpecStalk (genericPoint X) := by
  change Spec.map (𝟙 X.functionField) ≫ X.fromSpecStalk (genericPoint X) = _
  exact (congrArg (fun f : Spec X.functionField ⟶ Spec X.functionField =>
    f ≫ X.fromSpecStalk (genericPoint X)) (Spec.map_id X.functionField)).trans
      (Category.id_comp _)

end AlgebraicGeometry.Scheme
