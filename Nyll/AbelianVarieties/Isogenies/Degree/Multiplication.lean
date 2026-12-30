/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Isogenies.Degree.Polynomial
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawEtaleSchemeNsmul
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndKernelEtale

/-! # The degree of multiplication, including inseparable orders -/

@[expose] public section

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra Stacks.Groupoids
open scoped CategoryTheory.MonObj

/-- The degree of multiplication by any positive integer, including inseparable orders. -/
theorem endDegree_nsmul_idPoint_eq_pow
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : 0 < n) :
    L.endDegree (L.nsmul f n RelativeGroupLaw.idPoint) = n ^ (2 * g) := by
  let _ := L.grpObjOverMk
  let _ := L.pointGroup f
  have : AlgebraicGeometry.IsAbelianVariety K (Over.mk f) := abelianOverMk hA
  let b := (𝟙 (Over.mk f)) ^ (n : ℤ)
  have eq : overHomToSchemeHomOver b = L.nsmul f n idPoint := by
    change L.overEndEquiv ((𝟙 (Over.mk f)) ^ (n : ℤ)) = _
    rw [zpow_natCast, map_pow]
    exact L.pointGroup_pow_eq_nsmul f idPoint n
  have hom : L.IsHom L (overHomToSchemeHomOver b) := by
    rw [eq]
    exact fun t x y => L.pointEval_nsmul_mul hc n t x y
  have degree := Stacks.Groupoids.endDegree_zpow_id (Over.mk f) (n : ℤ)
    (Int.ofNat_ne_zero.mpr hn.ne')
  rw [dimensionOverMk (f := f) g, Int.natAbs_natCast] at degree
  exact (congrArg L.endDegree eq.symm).trans ((degreeOverMk L hA b hom).trans degree)

theorem endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : (n : K) ≠ 0) :
    L.endDegree (L.nsmul f n RelativeGroupLaw.idPoint) = n ^ (2 * g) := by
  apply endDegree_nsmul_idPoint_eq_pow K f L hc hA g n
  exact Nat.pos_of_ne_zero fun e => hn (by rw [e, Nat.cast_zero])

end GoodReductionJacobian.RelativeGroupLaw
