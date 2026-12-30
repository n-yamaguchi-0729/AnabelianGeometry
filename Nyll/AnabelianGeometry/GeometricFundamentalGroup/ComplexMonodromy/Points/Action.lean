/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Line
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Conjugacy
public import Mathlib.Topology.Covering.Quotient

/-!
# Action on the points of an affine Galois cover

Precomposition by the inverse automorphism acts continuously on complex
points and transitively in each fiber of the parameter map.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point

open Polynomial Topology

variable {K B : Type*} [Field K] [CommRing B] [Algebra K ℂ] [Algebra K B] {G : Type*} [Group G]
  [MulSemiringAction G B] [SMulCommClass G K B]

/-- The action on points is contragredient to that on the algebra. -/
noncomputable scoped instance : MulAction G (Point K B) where
  smul g x := ⟨x.hom.comp (MulSemiringAction.toAlgHom K B g⁻¹)⟩
  one_smul x := by
    ext b
    change x.hom ((1 : G)⁻¹ • b) = _
    rw [inv_one, one_smul]
  mul_smul g h x := by
    ext b
    change x.hom ((g * h)⁻¹ • b) = x.hom (h⁻¹ • g⁻¹ • b)
    rw [mul_inv_rev, mul_smul]

/-- Evaluation at a translated point. -/
theorem smul_hom_apply (g : G) (x : Point K B) (b : B) :
    (g • x).hom b = x.hom (g⁻¹ • b) := rfl

scoped instance : ContinuousConstSMul G (Point K B) where
  continuous_const_smul g := by
    rw [isClosedEmbedding_coordinates.isEmbedding.isInducing.continuous_iff]
    exact continuous_pi fun b => continuous_eval (g⁻¹ • b)

variable [Algebra K[X] B] [SMulCommClass G K[X] B]

/-- The action preserves the parameter. -/
theorem parameter_smul (g : G) (x : Point K B) : (g • x).parameter = x.parameter := by
  rw [parameter, smul_hom_apply, smul_algebraMap]
  rfl

/-- The fibers of the parameter are the orbits of the group. -/
theorem exists_smul_eq [Infinite K] [IsScalarTower K K[X] B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G K B]
    [Algebra.IsInvariant K[X] B G] (x y : Point K B) (h : x.parameter = y.parameter) :
    ∃ g : G, g • x = y := by
  obtain ⟨g, hg⟩ := exists_smul_point (A := K[X]) G x.hom y.hom
    (by rw [comp_algebraMap, comp_algebraMap, h])
  refine ⟨g⁻¹, Point.ext (AlgHom.ext fun b => ?_)⟩
  rw [smul_hom_apply, inv_inv, hg]

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point
