/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.DivisorArtinComparison
public import Nyll.EtaleFundamentalGroups.Tame.ArtinFrobeniusDetection
public import Nyll.EtaleFundamentalGroups.Tame.RayClass

/-! # Degree-zero reciprocity for the marked tame fundamental group -/

@[expose] public section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ClassFormation FunctionField.RayClass LocalClassFieldTheory
open ProCGroups.Abelian Topology

namespace EtaleFundamentalGroups.Tame

universe u

variable {k : Type u} [Field k] [Finite k]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "m" => Inertia.openSourceBoundaryModulus c j

/-- The actual abelianized tame arithmetic degree is surjective. -/
theorem tameAbelianDegree_surjective :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Function.Surjective (TopologicalAbelianization.lift (tameArithmeticDegree c j)) := by
  intro coefficient rational tower functionField principal z
  obtain ⟨g, hg⟩ := FunctionField.absoluteAbelianDegree_surjective k F z
  let e := tameRayEquiv c j
  refine ⟨e.symm (QuotientGroup.mk' (artinRaySubgroup m) g), ?_⟩
  rw [← tameRayEquiv_degree]
  change rayAbelianDegree m (e (e.symm _)) = _
  rw [e.apply_symm_apply, rayAbelianDegree_mk]
  exact hg

/-- The arithmetic degree kernel is precisely the degree-zero modulus
divisor class group via the original Artin comparison. -/
noncomputable def tameDegreeZeroDivisorArtinEquiv :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Multiplicative (Inertia.openSourceBoundaryModulus c j).ClassGroupZero ≃*
      (TopologicalAbelianization.lift (tameArithmeticDegree c j)).toMonoidHom.ker := by
  intro coefficient rational tower functionField principal
  let e := (tameRayEquiv c j).symm.toMulEquiv
  have he : (rayAbelianDegree m).ker.map e.toMonoidHom =
      (TopologicalAbelianization.lift (tameArithmeticDegree c j)).toMonoidHom.ker := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      change TopologicalAbelianization.lift (tameArithmeticDegree c j) (e a) = 1
      rw [← tameRayEquiv_degree]
      change rayAbelianDegree m ((tameRayEquiv c j) ((tameRayEquiv c j).symm a)) = 1
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact ha
    · intro hx
      refine ⟨tameRayEquiv c j x, ?_, ?_⟩
      · change rayAbelianDegree m ((tameRayEquiv c j) x) = 1
        rw [tameRayEquiv_degree]
        exact hx
      · exact (tameRayEquiv c j).symm_apply_apply x
  exact (divisorClassZeroArtinEquiv m).trans
    ((e.subgroupMap _).trans (MulEquiv.subgroupCongr he))

/-- An Abel divisor formed from rational places maps to the difference of
their original tame Artin Frobenius elements. -/
theorem tameDegreeZeroDivisorArtinEquiv_abel :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F]
      (v w : Place k F) (hv : m v = 0) (hw : m w = 0)
      (_hvdeg : v.deg = 1) (hwdeg : w.deg = 1),
    (tameDegreeZeroDivisorArtinEquiv c j
      (Multiplicative.ofAdd ((Inertia.openSourceBoundaryModulus c j).classAbel
        w hw hwdeg v))).val =
      rayClassToTameAbelian c j (arithmeticRayFrobenius m v hv) /
        rayClassToTameAbelian c j (arithmeticRayFrobenius m w hw) := by
  intro coefficient rational tower functionField principal v w hv hw hvdeg hwdeg
  change rayClassToTameAbelian c j
    (divisorClassZeroArtinEquiv m
      (Multiplicative.ofAdd ((Inertia.openSourceBoundaryModulus c j).classAbel
        w hw hwdeg v))).val = _
  rw [divisorClassZeroArtinEquiv_abel m v w hv hw hvdeg hwdeg, map_div]

end EtaleFundamentalGroups.Tame
