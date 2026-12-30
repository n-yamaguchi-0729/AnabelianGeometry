/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PullbackThetaBundleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.PicardRepresentabilityPoincarePullbackMulIso
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicallyTrivialTwistCohomology
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveGeometricFibreRiemannRochImpEq
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundleTensorPullbackTensorIso

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.SubsingletonH1FinrankH0FibrePoincareTensorSectionTwist

/-! # The square identity for translates of the theta bundle -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AlgebraicCurve hiding genus

namespace JacobianVarieties.Picard.Proofs.ThetaTranslation
namespace AlgebraicGeometry
namespace RelPicard.RigidifiedLineBundle

open _root_.AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}

/-- Tensor comparison over a test morphism. -/
noncomputable def sqTensorL {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) (L M : RigidifiedLineBundle c ε t) :
    ((L.tensor M).pullbackAlong ψ).L ≅ ((L.pullbackAlong ψ).tensor (M.pullbackAlong ψ)).L :=
  Scheme.Modules.pullbackTensorObjIso (baseChangeSnd c ψ) L.L M.L

end RelPicard.RigidifiedLineBundle
end AlgebraicGeometry
end JacobianVarieties.Picard.Proofs.ThetaTranslation

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve
open scoped CategoryTheory.MonObj

theorem nonempty_translate_thetaBundle_tensor_iso
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (J : RelativePic0Designation k c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    (hpr : IsProper J.toBase)
    (g : ℕ)
    (hg : ∀ (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ C)
      (_ : e.hom ≫ c = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (r : ℕ) (hr : 2 * g ≤ r)
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk J.toBase) :
    let _ : GrpObj (Over.mk J.toBase) :=
      (show RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition J from h).grpObj
    Nonempty (
      (Scheme.Modules.pullback
          (𝟙 (Over.mk J.toBase) * (CartesianMonoidalCategory.toUnit (Over.mk J.toBase) ≫
            x)).left).obj
        (thetaBundle c ε J.toBase h.poincare r (r + 1 - g)) ⊗
      (Scheme.Modules.pullback
          (𝟙 (Over.mk J.toBase) * (CartesianMonoidalCategory.toUnit (Over.mk J.toBase) ≫
            y)).left).obj
        (thetaBundle c ε J.toBase h.poincare r (r + 1 - g)) ≅
      (Scheme.Modules.pullback
          (𝟙 (Over.mk J.toBase) * (CartesianMonoidalCategory.toUnit (Over.mk J.toBase) ≫ (x *
            y))).left).obj
        (thetaBundle c ε J.toBase h.poincare r (r + 1 - g)) ⊗
      thetaBundle c ε J.toBase h.poincare r (r + 1 - g)) := by
  intro groupObject
  let rep : RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition J := h
  have : IsProper J.toBase := hpr
  let X := Over.mk J.toBase
  let B := Spec (CommRingCat.of k)
  let q : SchemeHomOver J.toBase (𝟙 B) := ⟨J.toBase, Category.comp_id _⟩
  let P := h.poincare
  let fibre (a : Over.mk (𝟙 B) ⟶ X) := P.pullbackAlong ⟨a.left, Over.w a⟩
  let shift (a : Over.mk (𝟙 B) ⟶ X) := 𝟙 X * (CartesianMonoidalCategory.toUnit X ≫ a)
  have geometric := forall_geometricFibre_riemannRoch_imp_eq_of_isAlgClosed
    k c ε (h𝔉 r).choose g hg
  have bound := hr.trans (Nat.le_succ r)
  have rank := subsingleton_H1_and_finrank_H0_fibre_poincare_tensor_sectionTwist
    k c ε J h g geometric r bound
  have compare (a : Over.mk (𝟙 B) ⟶ X) (N : RigidifiedLineBundle c ε (𝟙 B))
      (e : N.L ≅ (fibre a).L) :
      Nonempty ((Scheme.Modules.pullback (shift a).left).obj
        (thetaBundle c ε J.toBase P r (r + 1 - g)) ≅
          thetaBundle c ε J.toBase (P.tensor (N.pullbackAlong q)) r (r + 1 - g)) := by
    let u := CartesianMonoidalCategory.toUnit X ≫ a
    have unit : (CartesianMonoidalCategory.toUnit X).left = J.toBase := Over.toUnit_left
    have factor : postComp (⟨a.left, Over.w a⟩ : SchemeHomOver (𝟙 B) J.toBase) q =
        (⟨u.left, Over.w u⟩ : SchemeHomOver J.toBase J.toBase) :=
      Subtype.ext (congrArg (· ≫ a.left) unit).symm
    have pull : (N.pullbackAlong q).L ≅ (P.pullbackAlong ⟨u.left, Over.w u⟩).L := by
      rw [← factor]
      exact (Scheme.Modules.pullback (baseChangeSnd c q)).mapIso e ≪≫
        P.pullbackAlongPullbackAlongIso ⟨a.left, Over.w a⟩ q
    obtain ⟨mu⟩ := rep.nonempty_poincare_pullbackAlong_mul_iso (𝟙 X) u
    exact nonempty_pullback_thetaBundle_iso k c ε h𝔉 P r (r + 1 - g) rank
      ⟨(shift a).left, Over.w (shift a)⟩ (P.tensor (N.pullbackAlong q))
      ((P.pullbackAlongIdIso.symm ⊗ᵢ pull) ≪≫ mu.symm)
  obtain ⟨left⟩ := compare x (fibre x) (Iso.refl _)
  obtain ⟨right⟩ := compare y (fibre y) (Iso.refl _)
  obtain ⟨mul⟩ := rep.nonempty_poincare_pullbackAlong_mul_iso x y
  obtain ⟨product⟩ := compare (x * y) ((fibre x).tensor (fibre y)) mul.symm
  have zero : FibrewiseAlgEquivZero P := h.poincare_mem
  obtain ⟨square⟩ := nonempty_thetaBundle_tensor_pullbackAlong_tensor_iso_of_fibrewiseAlgEquivZero
    k c ε h𝔉 g geometric P zero (fibre x) (fibre y)
    (zero.pullback ⟨x.left, Over.w x⟩) (zero.pullback ⟨y.left, Over.w y⟩) r bound
  exact ⟨(left ⊗ᵢ right) ≪≫ square ≪≫ (product.symm ⊗ᵢ Iso.refl _)⟩

end AlgebraicGeometry.RelPicard
