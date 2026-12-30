/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.EndomorphismKernelCount
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeFlatFinite
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFinite
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFiniteEndKerStr
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Nyll.SchemeTheory.NoetherNormalization.LinearChange

/-! # Kernel degrees on a line in the endomorphism group

Compare the degree of the function field extension with the rank of the
fibre at the identity. Specializing the second variable of the Stacks degree
polynomial to one then gives the polynomial for an affine line.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra Stacks.Groupoids
open scoped CategoryTheory.MonObj

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

section Comparison

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (.of K)}

theorem abelianOverMk (hA : AbelianSchemePropertyBundle K f) [GrpObj (Over.mk f)] :
    AlgebraicGeometry.IsAbelianVariety K (Over.mk f) := by
  have : IsProper f := hA.proper
  have hv : IsVariety K f := { toIsIntegral := hA.isIntegral_of_field }
  have : GeometricallyIntegral (Over.mk f).hom := hA.geometricallyIntegral
  have : IsProper (Over.mk f).hom := hA.proper
  exact .mk (toIsProperVariety := .mk (toIsVariety := hv))

theorem dimensionOverMk [GrpObj (Over.mk f)] [AlgebraicGeometry.IsAbelianVariety K (Over.mk f)]
    (g : ℕ) [SmoothOfRelativeDimension g f] : abelianVarietyDimension (Over.mk f) = g := by
  have : IsIntegral A := GeometricallyIntegral.isIntegral_of_subsingleton (Over.mk f).hom
  have dim : topologicalKrullDim A = g := by
    rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
    simp only [SmoothOfRelativeDimension.localKrullDim_eq_over_field f g, iSup_const]
  exact_mod_cast (topologicalKrullDim_eq_abelianVarietyDimension (Over.mk f)).symm.trans dim

/-- The two notions of degree agree even when the kernel has positive dimension. -/
theorem degreeOverMk [IsAlgClosed K] (L : RelativeGroupLaw K f)
    (hA : AbelianSchemePropertyBundle K f) [GrpObj (Over.mk f)]
    [AlgebraicGeometry.IsAbelianVariety K (Over.mk f)]
    (b : Over.mk f ⟶ Over.mk f) (hom : L.IsHom L (overHomToSchemeHomOver b)) :
    L.endDegree (overHomToSchemeHomOver b) = Stacks.Groupoids.endDegree (Over.mk f) b := by
  let x := overHomToSchemeHomOver b
  have : IsProper f := hA.proper
  by_cases finite : IsFinite (L.endKerStr x)
  · have : IsIntegral A := hA.isIntegral_of_field
    have : IsFinite x.val := L.isFinite_of_isFinite_endKerStr K f x hom
    have : Flat x.val := AbelianSchemePropertyBundle.flat_of_isFinite K hA x
    let y := (L.one (𝟙 _)).val (IsLocalRing.closedPoint K)
    have rank := rank_at_point x y
    have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank b.left (x.val.finrank y) := rank
    exact (L.endDegree_of_rank x (x.val.finrank y)).trans
      (endDegree_eq_of_isFiniteLocallyFreeOfRank (Over.mk f) b _).symm
  · have nd : ¬ IsDominant b.left := by
      intro dominant
      have : IsProper b.left := isProper_left_of_isAbelianVariety (Over.mk f) b
      have : Surjective x.val :=
        surjective_of_isDominant_of_isClosed_range b.left b.left.isClosedMap.isClosed_range
      exact finite (L.isFinite_endKerStr_of_surjective K f hA x hom)
    exact (L.endDegree_of_not_isFinite x finite).trans
      (by rw [Stacks.Groupoids.endDegree, dite_eq_right nd])

/-- Forget the over-category presentation, preserving multiplication of arrows. -/
def overEndEquiv (L : RelativeGroupLaw K f) :
    let _ := L.grpObjOverMk
    let _ := L.pointGroup f
    (Over.mk f ⟶ Over.mk f) ≃* SchemeHomOver f f := by
  intro obj points
  exact { toEquiv := (triangleEquiv f f).symm
          map_mul' := L.overHomToSchemeHomOver_mul f }

private theorem lineHom (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    {a b : SchemeHomOver f f} (ha : L.IsHom L a) (hb : L.IsHom L b) (n : ℤ) :
    let _ := L.pointGroup f
    L.IsHom L (a ^ n * b) := by
  intro group T t x y
  let _ := L.pointCommGroup hc t
  have ma : L.pointEvalHom (L.mul t x y) a = L.pointEvalHom x a * L.pointEvalHom y a := ha t x y
  have mb : L.pointEvalHom (L.mul t x y) b = L.pointEvalHom x b * L.pointEvalHom y b := hb t x y
  change L.pointEvalHom (L.mul t x y) (a ^ n * b) =
    L.pointEvalHom x (a ^ n * b) * L.pointEvalHom y (a ^ n * b)
  simp only [map_mul, map_zpow, ma, mb, mul_zpow]
  exact mul_mul_mul_comm _ _ _ _

end Comparison

private theorem slice (P : MvPolynomial (Fin 2) ℚ) :
    ∃ q : Polynomial ℚ, q.natDegree ≤ P.totalDegree ∧
      ∀ x : ℚ, MvPolynomial.eval (Fin.cons x (fun _ : Fin 1 => (1 : ℚ))) P = q.eval x := by
  let e := (MvPolynomial.aeval (R := ℚ) (fun _ : Fin 1 => (1 : ℚ))).toRingHom
  refine ⟨(MvPolynomial.finSuccEquiv ℚ 1 P).map e, ?_, fun x => ?_⟩
  · refine Polynomial.natDegree_map_le.trans ?_
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree P 0
  · rw [Polynomial.eval_map, ← MvPolynomial.aeval_eq_eval]
    exact FieldArithmetic.Chapter06.aeval_finCons_eq_eval₂_finSuccEquiv x _ P

theorem exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (α β : SchemeHomOver f f)
    (hα : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) α =
        L.mul t (NeronModelInfra.schemeHomOverComp x α) (NeronModelInfra.schemeHomOverComp y α))
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β)) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ 2 * g ∧
      ∀ n : ℤ,
        ((L.endDegree (let _ : CommGroup (SchemeHomOver f f) := L.pointCommGroup hc f; α ^ n * β) :
          ℕ) : ℚ) = p.eval (n : ℚ) := by
  let _ := L.grpObjOverMk
  let _ := L.pointCommGroup hc f
  have : AlgebraicGeometry.IsAbelianVariety K (Over.mk f) := abelianOverMk hA
  let e := L.overEndEquiv
  let a := e.symm α
  let b := e.symm β
  obtain ⟨P, bound, eval⟩ := exists_mvPolynomial_endDegree_prod_zpow (Over.mk f) ![a, b]
  obtain ⟨q, deg, value⟩ := slice P
  rw [dimensionOverMk (f := f) g] at bound
  refine ⟨q, deg.trans bound, fun n => ?_⟩
  have eq : e (a ^ n * b) = α ^ n * β := by
    rw [map_mul, map_zpow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have hom : L.IsHom L (e (a ^ n * b)) := by
    rw [eq]
    exact lineHom L hc (a := α) (b := β) hα hβ n
  have comparison : L.endDegree (α ^ n * β) = Stacks.Groupoids.endDegree (Over.mk f) (a ^ n * b) :=
    (congrArg L.endDegree eq.symm).trans (degreeOverMk L hA (a ^ n * b) hom)
  have h := eval ![n, (1 : ℤ)]
  rw [Fin.prod_univ_two] at h
  change (Stacks.Groupoids.endDegree (Over.mk f) (a ^ n * b ^ (1 : ℤ)) : ℚ) = _ at h
  rw [zpow_one] at h
  rw [comparison, h, ← value]
  apply congrArg (fun c : Fin 2 → ℚ => MvPolynomial.eval c P)
  funext i
  fin_cases i
  · rfl
  · exact Int.cast_one

end GoodReductionJacobian.RelativeGroupLaw
