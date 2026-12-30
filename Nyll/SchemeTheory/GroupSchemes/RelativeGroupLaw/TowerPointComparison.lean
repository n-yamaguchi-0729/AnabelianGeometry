/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.AlgebraicPointsBaseChange

/-! # Actual algebraic points along a tower of scalar extensions -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R S T T' : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
variable [CommRing T'] [Algebra R T'] [Algebra S T'] [IsScalarTower R S T']
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative)

local notation "b" => Spec.algebraMap R S
local notation "s" => Spec.algebraMap S T
local notation "t" => Spec.algebraMap R T
local notation "H" => G.baseChange b
local notation "hcS" => IsCommutative.baseChange b hc

/-- A point of the base-changed group over a coefficient algebra in a tower
is the original point obtained by composing with the pullback projection. -/
noncomputable def algPointsBaseChangeEquivOfTower : (H).AlgPoints hcS T ≃+ G.AlgPoints hc T := by
  have h : s ≫ b = t := AlgPoints.specMap_comp_algebraMap (IsScalarTower.toAlgHom R S T)
  let normalize : SchemeHomOver (s ≫ b) f ≃ SchemeHomOver t f :=
    Equiv.subtypeEquivRight fun x ↦ by rw [h]
  let E : (H).AlgPoints hcS T ≃ G.AlgPoints hc T := (AlgPoints.equivPoint).trans
    ((baseChangePointEquiv b s).trans (normalize.trans AlgPoints.equivPoint.symm))
  refine ⟨E, fun x y ↦ ?_⟩
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  let x' := AlgPoints.toPoint x
  let y' := AlgPoints.toPoint y
  change (baseChangePointToBase b ((H).mul s x' y')).val =
    (G.mul t (normalize (baseChangePointToBase b x'))
      (normalize (baseChangePointToBase b y'))).val
  have hMul {Z : Scheme.{u}} {q q' : Z ⟶ Spec (CommRingCat.of R)}
      (hq : q = q') (a c : SchemeHomOver q f) :
      (G.mul q a c).val =
        (G.mul q' ⟨a.val, a.property.trans hq⟩ ⟨c.val, c.property.trans hq⟩).val := by
    subst q'
    rfl
  exact (congrArg Subtype.val (G.baseChangePointToBase_mul b s x' y')).trans (hMul h _ _)

/-- The comparison is the original projection on the underlying scheme maps. -/
theorem algPointsBaseChangeEquivOfTower_toPoint (x : (H).AlgPoints hcS T) :
    (AlgPoints.toPoint (G.algPointsBaseChangeEquivOfTower hc x)).val =
      (AlgPoints.toPoint x).val ≫ pullback.fst f b := rfl

/-- Extension of the top coefficient commutes with the actual group-scheme
base-change comparison along the lower part of the tower. -/
theorem algPointsBaseChangeEquivOfTower_map (a : T →ₐ[S] T') (x : (H).AlgPoints hcS T) :
    G.algPointsBaseChangeEquivOfTower hc (AlgPoints.map a x) =
      AlgPoints.map (a.restrictScalars R) (G.algPointsBaseChangeEquivOfTower hc x) := by
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  rw [algPointsBaseChangeEquivOfTower_toPoint, AlgPoints.toPoint_map_coe,
    AlgPoints.toPoint_map_coe, algPointsBaseChangeEquivOfTower_toPoint]
  exact Category.assoc _ _ _

end GoodReductionJacobian.RelativeGroupLaw
