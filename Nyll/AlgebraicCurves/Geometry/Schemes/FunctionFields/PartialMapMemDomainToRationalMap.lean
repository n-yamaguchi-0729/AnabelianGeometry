/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Extending the generic representative across a valuation stalk -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk
namespace ValuativePartialMap

variable {X Y S : Scheme.{u}}

theorem fromSpecStalkOfMem_eq_of_specializes (U : X.Opens) {ξ x : X} (h : ξ ⤳ x)
    (hx : x ∈ U) (hξ : ξ ∈ U) :
    U.fromSpecStalkOfMem ξ hξ =
      Spec.map (X.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem x hx := by
  apply (cancel_mono U.ι).mp
  simp only [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem partialMap_fromSpecStalkOfMem_eq_of_specializes (f : X.PartialMap Y) {ξ x : X}
    (h : ξ ⤳ x) (hx : x ∈ f.domain) (hξ : ξ ∈ f.domain) :
    f.fromSpecStalkOfMem hξ =
      Spec.map (X.presheaf.stalkSpecializes h) ≫ f.fromSpecStalkOfMem hx := by
  unfold Scheme.PartialMap.fromSpecStalkOfMem
  exact (congrArg (· ≫ f.hom)
    (fromSpecStalkOfMem_eq_of_specializes f.domain h hx hξ)).trans (Category.assoc _ _ _)

theorem partialMap_fromFunctionField_eq_of_mem [IrreducibleSpace X] (f : X.PartialMap Y)
    {x : X} (hx : x ∈ f.domain) :
    f.fromFunctionField =
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
        f.fromSpecStalkOfMem hx := by
  exact partialMap_fromSpecStalkOfMem_eq_of_specializes f (genericPoint_specializes x) hx
    ((genericPoint_specializes x).mem_open f.domain.is_open' hx)

theorem ofHom_algebraMap_stalk_functionField [IrreducibleSpace X] (x : X) :
    CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) =
      X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) := rfl

theorem existence_of_universallyClosed (f : Y ⟶ S) [hf : UniversallyClosed f] :
    ValuativeCriterion.Existence f := by
  rw [UniversallyClosed.eq_valuativeCriterion] at hf
  exact hf.1

end ValuativePartialMap

open ValuativePartialMap

theorem _root_.AlgebraicGeometry.Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk
  {X Y S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [LocallyOfFiniteType sY] (hY : ValuativeCriterion.Existence sY) (f : X.PartialMap Y)
    (hf : f.hom ≫ sY = f.domain.ι ≫ sX) (x : X) (hx : ValuationRing (X.presheaf.stalk x)) :
    x ∈ f.toRationalMap.domain := by
  let j := Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))
  have sq : CommSq f.fromFunctionField j sY (X.fromSpecStalk x ≫ sX) := by
    constructor
    unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
    rw [Category.assoc, hf, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc (genericPoint_specializes x) sX).symm
  have : ValuationRing (X.presheaf.stalk x) := hx
  have : sq.HasLift := hY (ValuativeCommSq.mk (X.presheaf.stalk x) X.functionField _ _ sq)
  obtain ⟨V, hxV, g, hg, _⟩ := spread_out_of_isGermInjective' sX sY sq.lift sq.fac_right
  let a : X.PartialMap Y := ⟨V, V.is_open'.dense ⟨x, hxV⟩, g⟩
  have generic : a.fromFunctionField = f.fromFunctionField := by
    rw [partialMap_fromFunctionField_eq_of_mem a (x := x) hxV]
    exact (congrArg (j ≫ ·) hg.symm).trans sq.fac_left
  have equal := Scheme.RationalMap.eq_of_fromFunctionField_eq a.toRationalMap f.toRationalMap
    generic
  rw [← equal]
  exact a.le_domain_toRationalMap hxV

end Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk
end AlgebraicCurves.Geometry.Schemes.Proofs
