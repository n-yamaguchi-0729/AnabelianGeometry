/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Ramification.Ramification
public import Nyll.AlgebraicCurves.Models.Sections.RationalSectionBoundaryPlace
public import Nyll.AlgebraicCurves.Places.Ramification.LocalUnramifiedRamification
public import Nyll.AlgebraicCurves.Places.ValuationRings.IsRationalRangeStalkSectionEq
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
public import Nyll.SchemeTheory.FiniteEtale.Geometry

import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq

/-!
# Finite étale curve maps and the original closed-point places

The map on function fields is identified by the actual generic-point square.
The existing local unramified criterion then applies to the actual stalk map
at every closed point. Neither algebraic closedness nor a choice of rational
points representing all places is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicCurve.CurveModel

universe u v w

variable {k : Type u} [Field k]
variable {F : Type v} {E : Type w} [Field F] [Field E]
variable [Algebra k F] [Algebra k E]

/-- A finite étale map of the actual smooth proper curve models induces
the original place restriction and has ramification index one at every
closed point. The field embedding is identified by its generic square. -/
theorem closedPoint_restrictAlong_ramificationIndex_eq_one_of_finiteEtale
    (M : CurveModel k F) (N : CurveModel k E)
    (φ : F →ₐ[k] E) (hφ : φ.toRingHom.IsIntegral)
    (π : N.C ⟶ M.C) [IsFinite π] [Etale π]
    (hgeneric : N.C.fromSpecStalk (genericPoint N.C) ≫ π =
      Spec.map (CommRingCat.ofHom
        (N.ffEquiv.toRingHom.comp (φ.toRingHom.comp M.ffEquiv.symm.toRingHom))) ≫
          M.C.fromSpecStalk (genericPoint M.C))
    (y : closedPoints N.C) :
    ∃ hx : IsClosed ({π y.val} : Set M.C),
      (N.placeOfPoint y).restrictAlong φ hφ = M.placeOfPoint ⟨π y.val, hx⟩ ∧
        Place.ramificationIndexAlong φ (N.placeOfPoint y) = 1 := by
  have square :=
    open AlgebraicCurves.Models.Proofs.GermToFunctionField_app_eq_of_fromSpecStalk_comp_eq in
    AlgebraicCurve.GlueAux.comp_algebraMap_stalk_eq
      π _ hgeneric y.val
  have hx : IsClosed ({π y.val} : Set M.C) := by
    simpa only [Set.image_singleton] using π.isClosedMap {y.val} y.property
  let x : closedPoints M.C := ⟨π y.val, hx⟩
  let eX := M.stalkValuationEquiv x
  let eY := N.stalkValuationEquiv y
  let : Algebra (M.C.presheaf.stalk x.val) (N.C.presheaf.stalk y.val) :=
    (π.stalkMap y.val).hom.toAlgebra
  have : IsLocalHom
      (algebraMap (M.C.presheaf.stalk x.val) (N.C.presheaf.stalk y.val)) :=
    inferInstanceAs (IsLocalHom (π.stalkMap y.val).hom)
  have : Algebra.EssFiniteType (M.C.presheaf.stalk x.val) (N.C.presheaf.stalk y.val) :=
    LocallyOfFiniteType.stalkMap π y.val
  have : Algebra.FormallyUnramified
      (M.C.presheaf.stalk x.val) (N.C.presheaf.stalk y.val) :=
    FormallyUnramified.stalkMap π y.val
  have hcompat : ∀ a : M.C.presheaf.stalk x.val,
      ((eY (algebraMap (M.C.presheaf.stalk x.val) (N.C.presheaf.stalk y.val) a) :
        (N.placeOfPoint y).toValuationSubring) : E) =
        φ ((eX a : (M.placeOfPoint x).toValuationSubring) : F) := by
    intro a
    change N.ffEquiv.symm
        (algebraMap (N.C.presheaf.stalk y.val) N.C.functionField (π.stalkMap y.val a)) =
      φ (M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField a))
    exact (congrArg N.ffEquiv.symm (DFunLike.congr_fun square.symm a)).trans
      (N.ffEquiv.symm_apply_apply _)
  exact ⟨hx,
    Place.restrictAlong_eq_of_local_map φ hφ (M.placeOfPoint x) (N.placeOfPoint y)
      eX eY hcompat,
    Place.ramificationIndexAlong_eq_one_of_local_map φ hφ
      (M.placeOfPoint x) (N.placeOfPoint y) eX eY hcompat⟩


end AlgebraicCurve.CurveModel
