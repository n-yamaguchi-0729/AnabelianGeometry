/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.IsoTensorUnitFibrewiseAlgebraicEquivalence
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.TwistModulePullbackIsoPullback
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IdealProductDivisor
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorEulerCharTensorLineBundleEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorIEqZeroSchemeIdealEulerCharEqSmoothFibre
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.EtaleQuotientMorphism

/-! # Effective representatives of degree-zero classes -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian AlgebraicCurve MonoidalCategory

section Representatives

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c}

/-- An effective divisor can be prescribed as the negative part whenever
adding it to a degree-zero class gives a positive Euler characteristic. -/
theorem exists_rigidifiedDifference [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] {K : Type u} [Field K] [IsAlgClosed K]
    {s : Spec (.of K) ⟶ Spec (.of R)} {n : ℕ} (B : RelEffCartierDiv c n s)
    (M : RigidifiedLineBundle c ε s) (hM : FibrewiseAlgEquivZero M)
    (V : (pullback c s).TwoAffineOpenCover)
    (pos : 0 < V.eulerNumber (pullback.snd c s) (𝟙_ _) + n) :
    ∃ E : RelEffCartierDiv c n s, Nonempty (E.rigidifiedDifference c ε B.I ≅ M.L) := by
  obtain ⟨E, ⟨i⟩⟩ := exists_effectiveDifference B M.isInvertible V
    (hM.overField.eulerNumber_eq _ V M.isInvertible) pos
  exact ⟨E, ⟨Scheme.Modules.rigidifyMapIso _ _ i ≪≫
    (RigidifiedLineBundle.nonempty_ofInvertible_iso_of_rigidified M).some⟩⟩

end Representatives

theorem surjective_of_poincare_pullbackAlong_iso_twistModule
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (_h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {Y : Scheme.{u}} {y : Y ⟶ Spec (CommRingCat.of R)} {𝒟 : RelEffCartierDiv c g y} (hU :
      𝒟.IsUniversal)
    (aj : Y ⟶ D.P) (haj : aj ≫ D.toBase = y)
    (hclass : Nonempty ((h.poincare.pullbackAlong (⟨aj, haj⟩ : SchemeHomOver y D.toBase)).L ≅
      𝒟.twistModule c ε)) :
    Surjective aj := by
  apply AlgebraicGeometry.surjective_of_forall_isAlgClosed
  intro K _ _ a
  let s := a ≫ D.toBase
  let x : SchemeHomOver s D.toBase := ⟨a, rfl⟩
  let p := pullback.snd c s
  have : IsIntegral (pullback c s) := GeometricallyIntegral.geometrically_isIntegral
    (f := c) s (pullback.fst c s) p (IsPullback.of_hasPullback c s)
  have : SmoothOfRelativeDimension 1 p := SmoothOfRelativeDimension.pullback_snd 1 c s
  obtain ⟨V⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K p
  obtain ⟨h₁, h₀⟩ :=
    Scheme.TwoAffineOpenCover.finrank_H1_sectionsOf_unit_eq_and_finrank_H0_eq_one K p g (hg K s) V
  obtain ⟨B, eq⟩ := exists_marked_multiple ε s g
  obtain ⟨E, rep⟩ := exists_rigidifiedDifference B (h.poincare.pullbackAlong x)
    (FibrewiseAlgEquivZero.pullback x h.poincare_mem) V (by
      change 0 < V.eulerNumber p (SheafOfModules.unit (pullback c s).ringCatSheaf) + g
      unfold Scheme.TwoAffineOpenCover.eulerNumber
      rw [h₀, h₁]
      omega)
  rw [eq] at rep
  let u : SchemeHomOver s y := ⟨hU.lift E, hU.lift_comp E⟩
  let F : SchemeHomOver y D.toBase := ⟨aj, haj⟩
  have natural := RelEffCartierDiv.nonempty_twistModule_pullbackAlong_iso_pullback c ε u 𝒟
  have pull : 𝒟.pullbackAlong u.val u.property = E := hU.pullbackAlong_lift E
  rw [pull] at natural
  refine ⟨u.val, congrArg Subtype.val (h.ext_of_iso s (postComp F u) x ?_)⟩
  exact ⟨(h.poincare.pullbackAlongPullbackAlongIso F u).symm ≪≫
    (Scheme.Modules.pullback (baseChangeSnd c u)).mapIso hclass.some ≪≫
    natural.some.symm ≪≫ rep.some⟩

end AlgebraicGeometry.RelPicard

end
