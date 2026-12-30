/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveCurveModelIsoPullback
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PullbackSectionThetaBundlePoincareEqZeroIff
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.Pic0EquivPointsNontrivialH0IffEllPos
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensDegreeEqSubOneEllEqZero
public import Nyll.AlgebraicCurves.Divisors.Principal.MemPrincipalEllPosAdd

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionDifferenceIdeal

/-! # The rational stabilizer of the theta locus -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AlgebraicCurve hiding genus

namespace JacobianVarieties.Picard.Proofs.ThetaStabilizer.StabJacSol

theorem pullbackSection_zero {X X' : Scheme.{u}} (F : X' ⟶ X) (M : X.Modules) :
    Scheme.Modules.pullbackUnitHom F (0 : 𝟙_ X.Modules ⟶ M) = 0 := by
  have h := Scheme.Modules.pullbackSection_sub F (0 : 𝟙_ X.Modules ⟶ M) 0
  rw [sub_self, sub_self] at h
  exact h

end JacobianVarieties.Picard.Proofs.ThetaStabilizer.StabJacSol

open JacobianVarieties.Picard.Proofs.ThetaStabilizer.StabJacSol

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve
open scoped CategoryTheory.MonObj

theorem exists_thetaSection_ne_zero_and_stabilizer_trivial
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (J : RelativePic0Designation k c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    (hsm : Smooth J.toBase) (hpr : IsProper J.toBase)
    (g : ℕ)
    (hg : ∀ (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ C)
      (_ : e.hom ≫ c = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (hg₁ : 1 ≤ g) (r : ℕ) (hr : 2 * g ≤ r) :
    let _ : GrpObj (Over.mk J.toBase) :=
      (show RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition J from h).grpObj
    ∃ θ : 𝟙_ J.P.Modules ⟶ thetaBundle c ε J.toBase h.poincare r (r + 1 - g),
      θ ≠ 0 ∧
      ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk J.toBase,
        (∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk J.toBase,
          Scheme.Modules.pullbackUnitHom z.left θ = 0 ↔
            Scheme.Modules.pullbackUnitHom (z * x).left θ = 0) →
        x = 1 := by
  intro groupObject
  classical
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  let _ := (baseToFunctionField c).toAlgebra
  obtain ⟨curve, finite⟩ := literalCurveModel_functionField_properties c
  let model := literalCurveModel c
  obtain ⟨canonical, genusC, rr⟩ := exists_canonicalDivisor_genus_riemannRoch k C.functionField
  have same := hg C.functionField model (Iso.refl C) (Category.id_comp _) canonical genusC rr
  subst genusC
  obtain ⟨points, product, correspondence⟩ :=
    exists_pic0_equiv_points_nontrivial_H0_iff_ell_pos k c ε J h model (Iso.refl C)
      (Category.id_comp _) ε (Category.comp_id _)
  obtain ⟨θ, test⟩ :=
    exists_pullbackSection_thetaBundle_poincare_eq_zero_iff k c ε h𝔉 J h hsm hpr g hg hg₁ r hr
  let v := model.pointEquivPlace ε
  have : Nonempty (Place k C.functionField) := ⟨v⟩
  let A : Divisor k C.functionField := Finsupp.single v ((g - 1 : ℕ) : ℤ)
  have deg : Divisor.degree A = (g : ℤ) - 1 := by
    rw [show A = Finsupp.single v ((g - 1 : ℕ) : ℤ) from rfl, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one, Nat.cast_sub hg₁, Nat.cast_one]
  let centre (D : Divisor k C.functionField) (d : Divisor.degree D = (g : ℤ) - 1) :
      Divisor.degZero (K := k) (F := C.functionField) :=
    ⟨D - A, Divisor.mem_degZero.mpr (by rw [map_sub, d, deg, sub_self])⟩
  have criterion (D : Divisor k C.functionField) (d : Divisor.degree D = (g : ℤ) - 1)
      (u : Divisor.degZero (K := k) (F := C.functionField)) :
      Scheme.Modules.pullbackUnitHom (points (Pic0.mk (centre D d + u))).left θ = 0 ↔
        0 < ell (D + u.val) := by
    refine (test _).trans ((correspondence _ (g - 1)).trans ?_)
    change 0 < ell ((D - A + u.val) + A) ↔ _
    rw [add_right_comm, sub_add_cancel]
  have initial (D : Divisor k C.functionField) (d : Divisor.degree D = (g : ℤ) - 1) :
      Scheme.Modules.pullbackUnitHom (points (Pic0.mk (centre D d))).left θ = 0 ↔ 0 < ell D := by
    have h := criterion D d 0
    erw [AddSubgroup.coe_zero, add_zero, add_zero] at h
    exact h
  refine ⟨θ, ?_, ?_⟩
  · obtain ⟨D, d, no⟩ := RROpens.exists_degree_eq_sub_one_and_ell_eq_zero canonical g rr
    intro zero
    have pos := (initial D d).mp (by rw [zero]; exact pullbackSection_zero _ _)
    exact (Nat.ne_of_gt pos) no
  intro x invariant
  obtain ⟨u, hu⟩ := Pic0.mk_surjective (points.symm x)
  have eq : points (Pic0.mk u) = x := (congrArg points hu).trans (points.apply_symm_apply x)
  have principal : u.val ∈ Divisor.principal (K := k) (F := C.functionField) := by
    apply Divisor.mem_principal_of_forall_ell_pos_add canonical g rr u.val
      (Divisor.mem_degZero.mp u.property)
    intro D d positive
    apply (criterion D d u).mp
    rw [Pic0.mk_add, product, eq]
    exact (invariant _).mp ((initial D d).mpr positive)
  have zero : Pic0.mk u = 0 := (QuotientAddGroup.eq_zero_iff u).mpr
    (AddSubgroup.mem_addSubgroupOf.mpr principal)
  rw [← eq, zero]
  apply mul_left_cancel (a := points 0)
  rw [← product, add_zero, mul_one]

end AlgebraicGeometry.RelPicard
