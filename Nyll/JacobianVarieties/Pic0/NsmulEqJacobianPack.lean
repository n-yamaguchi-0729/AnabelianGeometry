/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField
public import Nyll.JacobianVarieties.Pic0.RelativeGroupLawEquivCurveModel
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFiniteFlatSchemeNsmul
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawSurjectiveSchemeNsmulFlat
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.SchemeTheory.LocalGeometry.Points

/-! # Dividing a degree-zero divisor class

Use the pointed smooth model to obtain a Jacobian with a group law over
every test scheme. The division argument then only needs a rational lift
along the finite flat multiplication map.
-/

@[expose] public section

open AlgebraicCurve AlgebraicGeometry GoodReductionJacobian CategoryTheory NeronModelInfra

namespace AlgebraicCurve.Pic0

theorem divideOnModel {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] [IsCurveOver K F] (M : CurveModel K F)
    (s : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (n : ℕ) (unit : IsUnit (n : K)) (x : Pic0 K F) :
    ∃ y : Pic0 K F, n • y = x := by
  obtain ⟨A, f, L, _, points, bundle, comm, _, add, _⟩ :=
    exists_relativeGroupLaw_equiv_of_curveModel K F M s
  have : IsProper f := bundle.proper
  have : IsIntegral A := bundle.isIntegral_of_field
  obtain ⟨finite, flat⟩ := L.isFinite_and_flat_schemeNsmul_of_isUnit bundle comm n unit
  have : Surjective (L.schemeNsmul n) := L.surjective_schemeNsmul_of_flat_of_field comm n
  obtain ⟨z, lift⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
    (L.schemeNsmul n) (points x).val
  have overBase : z ≫ f = 𝟙 _ := by
    rw [← L.schemeNsmul_over n, ← Category.assoc, lift, (points x).property]
  obtain ⟨y, hy⟩ := points.surjective ⟨z, overBase⟩
  let _ := L.pointGroup (𝟙 (Spec (.of K)))
  let e : Multiplicative (Pic0 K F) →* SchemeHomOver (𝟙 (Spec (.of K))) f :=
    MonoidHom.mk' (fun a => points a.toAdd) (fun a b => add a.toAdd b.toAdd)
  refine ⟨y, points.injective ?_⟩
  have power : points (n • y) = L.nsmul (𝟙 _) n (points y) :=
    map_pow e (Multiplicative.ofAdd y) n
  rw [power, hy]
  exact Subtype.ext ((L.nsmul_point_coe n ⟨z, overBase⟩).trans lift)

end AlgebraicCurve.Pic0
