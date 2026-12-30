/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameGeneralizedJacobianKernel
public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineRatFuncModel
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveModelIsoFunctionField
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusIso
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFRatFuncEqZeroAlgClosed
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeEqFinrankAdjoinEqMaxNegOrd
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveFiniteDimensionalAdjoinSimple
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Nyll.EtaleFundamentalGroups.Tame.RationalPointFrobenius
public import Nyll.SchemeTheory.ProjectiveSpace.PuncturedProjectiveLineBaseChange

/-! # Positive-genus separation by actual rational-point ray Frobenius -/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.ProjSpace FunctionField.RayClass
open AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map.AlgebraicGeometry.ProjSpace

namespace EtaleFundamentalGroups.Tame

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
  projectiveLine_smoothOfRelativeDimension projectiveSpace_geometricallyIntegral

private theorem nonempty_ratFunc_algEquiv_of_single_pole
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (p q : Place k F) (hpq : p ≠ q) (hq : q.deg = 1)
    (x : F) (h : ∀ v : Place k F, v.ord x =
      (Finsupp.single p 1 - Finsupp.single q 1 : Divisor k F) v) :
    Nonempty (RatFunc k ≃ₐ[k] F) := by
  classical
  have hqord : q.ord x = -1 := by
    rw [h, sub_apply, Finsupp.single_eq_of_ne hpq.symm, Finsupp.single_eq_same, zero_sub]
  have htrans : Transcendental k x := q.transcendental_of_ord_ne_zero (by rw [hqord]; norm_num)
  have : Nonempty (Place k F) := ⟨q⟩
  have : FiniteDimensional k (LSpace (0 : Divisor k F)) := finiteDimensional_lSpace_zero k F
  have : FiniteDimensional (IntermediateField.adjoin k {x}) F :=
    IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType htrans
  let D : Divisor k F := Finsupp.single q 1
  have hD (v : Place k F) : D v = max 0 (-v.ord x) := by
    change (Finsupp.single q (1 : ℤ)) v = _
    by_cases hv : v = q
    · subst v
      rw [Finsupp.single_eq_same, hqord]
      norm_num
    · rw [Finsupp.single_eq_of_ne hv, h, sub_apply, Finsupp.single_eq_of_ne hv, sub_zero]
      by_cases hvp : v = p
      · subst v
        rw [Finsupp.single_eq_same]
        norm_num
      · rw [Finsupp.single_eq_of_ne hvp, neg_zero, max_self]
  have hd : Divisor.degree D = 1 := by
    change Divisor.degree (Finsupp.single q (1 : ℤ)) = 1
    rw [Divisor.degree_single, hq]
    norm_num
  have hdegree := (Divisor.degree_eq_finrank_adjoin_of_eq_max_neg_ord x htrans D hD).symm.trans hd
  have hn : Module.finrank (IntermediateField.adjoin k {x}) F = 1 := by exact_mod_cast hdegree
  let htop := IntermediateField.finrank_eq_one_iff_eq_top.mp hn
  exact ⟨(RatFunc.algEquivOfTranscendental x htrans).trans
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)⟩

private theorem projectiveLine_geometricGenus_eq_zero (k : Type u) [Field k] :
    geometricGenus k (π k 1) = 0 := by
  let Ω := AlgebraicClosure k
  let c := π k 1
  let d := π Ω 1
  let b := Spec.algebraMap k Ω
  let f := Limits.pullback.snd c b
  let _ : Algebra Ω (projectiveLineScheme Ω).functionField := (baseToFunctionField d).toAlgebra
  let _ : Algebra Ω (Limits.pullback c b : Scheme).functionField :=
    (baseToFunctionField f).toAlgebra
  let e := projectiveLineBaseChangeIso k Ω
  have he : e.hom ≫ f = d := projectiveLineBaseChangeIso_hom_snd k Ω
  have : IsIntegral (Limits.pullback c b : Scheme) := IsIntegral.of_isIso e.hom
  obtain ⟨E⟩ := nonempty_algEquiv_functionField_of_iso d f e he
  exact (geometricGenus_eq_genusFF_baseChange k c Ω).trans
    ((genusFF_eq_of_algEquiv ((projectiveLineRatFuncAlgEquiv Ω).trans E)).symm.trans
      (genusFF_ratFunc_eq_zero_of_isAlgClosed Ω))

variable {k : Type u} [Field k] [Finite k] {C U : Scheme.{u}}
  [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ C) [IsOpenImmersion j]

local notation "F" => U.functionField

/-- In positive genus the Artin value of an original rational point
determines the point for every open, including the proper curve itself. -/
theorem rationalPointRayFrobenius_injective_of_genus_pos (hg : 0 < geometricGenus k c) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Function.Injective (fun P =>
      (rationalPointRayFrobenius c j P :
        LocalClassFieldTheory.localAbsoluteAbelianProfinite F ⧸
          artinRaySubgroup (Inertia.openSourceBoundaryModulus c j))) := by
  intro coefficient rational tower functionField principal P Q hPQ
  let e := Inertia.rationalPointEquivDegreeOneInteriorPlace c j
  let p := (e P).val
  let q := (e Q).val
  apply e.injective
  apply Subtype.ext
  change p = q
  by_contra hpq
  obtain ⟨x, hx, _⟩ := exists_principal_of_arithmeticRayFrobenius_eq
    (Inertia.openSourceBoundaryModulus c j) p q (e P).property.1 (e Q).property.1 hPQ
  have : IsCurveOver k F := FunctionField.isCurveOver k F
  have : Algebra.EssFiniteType k F := FunctionField.essFiniteType k F
  obtain ⟨f⟩ := nonempty_ratFunc_algEquiv_of_single_pole p q hpq (e Q).property.2 (x : F) hx
  let M := boundaryCurveModel c j
  let N := projectiveLineRatFuncModel k
  obtain ⟨i, hi, _⟩ := M.exists_iso_comp_toBase_eq_functionFieldMap_eq f.symm N
  have hg₀ : geometricGenus k c = 0 :=
    (geometricGenus_eq_of_iso k c (π k 1) i hi).trans (projectiveLine_geometricGenus_eq_zero k)
  exact (Nat.ne_of_gt hg) hg₀

end EtaleFundamentalGroups.Tame
