/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.ProjBasicOpen
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.FiniteBySectionsTensorPow
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.FiniteBySectionsTensorPowThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.InvertibleThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.SubsingletonH1FinrankH0FibrePoincareTensorSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.InvertibleTensorPow
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.PicardRepresentabilityBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PullbackFstThetaBundleIsoBaseChange
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteBySections
public import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafCohomologyIso
public import Nyll.AlgebraicCurves.Geometry.Curves.ConnectedFibreRiemannRochGenus
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataBaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.FiniteToProjCompleteOrthogonalIdempotents
public import Nyll.SchemeTheory.RingTheory.Idempotents.NoetherianConnectedIdempotents

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange

/-! # Finite projection using fibrewise presentations -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A projective target is allowed to vary across connected components. -/
def HasFiniteProjection (X : Scheme.{u}) : Prop :=
  ∃ (A σ : Type u) (_ : CommRing A) (_ : SetLike σ A) (_ : AddSubgroupClass σ A)
    (B : ℕ → σ) (_ : GradedRing B) (p : X ⟶ Proj B), IsFinite p

/-- The witnesses need not be powers of the literal restriction, which lets
one present them on a separately constructed model of the fibre. -/
theorem projection_of_fibre_models {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f]
    (L : X.Modules) (inv : Scheme.Modules.IsInvertible L)
    (models : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      ∃ M : (pullback f (specMap R K)).Modules,
        Nonempty ((Scheme.Modules.pullback (pullback.fst f (specMap R K))).obj L ≅ M) ∧
        ∃ n : ℕ, Scheme.Modules.FiniteBySections (M.tensorPow n) (baseChange R f K) ∧
          ∀ W : (pullback f (specMap R K)).OrderedAffineCover,
            Subsingleton ((Scheme.Modules.toOModulePresheaf (baseChange R f K)
              (M.tensorPow n)).HSucc W 0)) :
    HasFiniteProjection X := by
  classical
  have finite := Scheme.Modules.exists_finiteBySections_tensorPow_of_forall_geometricFibre R f L inv
    (fun U n => OModulePresheaf.cechFinite_ofModules_of_locallyTrivial f _
      (inv.tensorPow n).exists_trivialization U) ?fibre
  case fibre =>
    intro K _ _ _
    obtain ⟨M, ⟨e⟩, n, finite, vanishes⟩ := models K
    let compare := Scheme.Modules.pullbackTensorPowIso (pullback.fst f (specMap R K)) L n ≪≫
      Scheme.Modules.tensorPowMapIso e n
    refine ⟨n, Scheme.Modules.FiniteBySections.of_iso compare.symm finite, fun W => ?_⟩
    have := vanishes W
    exact Scheme.Modules.subsingleton_HSucc_of_iso (baseChange R f K) W compare.symm 0
  obtain ⟨_, d, presentation, mapFinite⟩ := finite
  exact ⟨_, _, inferInstance, inferInstance, inferInstance,
    MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R, inferInstance, presentation.toProj,
      mapFinite⟩

section Picard

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c}

theorem unbounded_base_change
    (unbounded : ∀ n : ℕ, ∃ F : FiniteMapData c ε, n ≤ F.m)
    (A : Type u) [CommRing A] [Algebra R A] :
    ∀ n : ℕ, ∃ F : FiniteMapData (baseChange R c A) (sectionBaseChange A ε), n ≤ F.m :=
  fun n => (unbounded n).elim fun F bound => ⟨F.baseChangeData A, bound⟩

theorem connected_picard_projection [IsNoetherianRing R] [ConnectedSpace (PrimeSpectrum R)]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (unbounded : ∀ n : ℕ, ∃ F : FiniteMapData c ε, n ≤ F.m)
    {D : RelativePic0Designation R c} (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase] :
    HasFiniteProjection D.P := by
  obtain ⟨g, genus⟩ := exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_connectedSpace
    R c ε (unbounded 0).choose
  let r := 2 * g
  let d := r + 1 - g
  have ranks := subsingleton_H1_and_finrank_H0_fibre_poincare_tensor_sectionTwist
    R c ε D h g genus r (by unfold r; omega)
  refine projection_of_fibre_models D.toBase (thetaBundle c ε D.toBase h.poincare r d)
    (isInvertible_thetaBundle R c ε unbounded h.poincare r d ranks) ?_
  intro K _ _ _
  obtain ⟨q, ⟨i⟩⟩ := exists_representsRelSubPic_baseChange R c ε D h K
  refine ⟨_, nonempty_pullback_fst_thetaBundle_iso_baseChange R c ε unbounded D.toBase
    h.poincare r d ranks K q.poincare i, ?_⟩
  exact exists_finiteBySections_tensorPow_thetaBundle_of_isAlgClosed K (baseChange R c K)
    (sectionBaseChange K ε) (unbounded_base_change unbounded K) (D.baseChange K) q
    (inferInstanceAs (Smooth (pullback.snd D.toBase (specMap R K))))
    (inferInstanceAs (IsProper (pullback.snd D.toBase (specMap R K))))
    (inferInstanceAs (GeometricallyConnected (pullback.snd D.toBase (specMap R K))))
    g (genus K (specMap R K)) r le_rfl

end Picard

theorem exists_isAffineOpen_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (hsm : Smooth D.toBase) (hpr : IsProper D.toBase) (hgc : GeometricallyConnected D.toBase) :
    ∀ S : Finset D.P, ∃ U : D.P.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U := by
  suffices models : ∃ (A σ : Type u) (_ : CommRing A) (_ : SetLike σ A)
      (_ : AddSubgroupClass σ A) (grading : ℕ → σ) (_ : GradedRing grading)
      (f : D.P ⟶ Proj grading), IsFinite f by
    obtain ⟨_, _, _, _, _, grading, _, f, finite⟩ := models
    exact exists_isAffineOpen_forall_mem_of_isAffineHom_proj grading f
  obtain ⟨m, e, partition, connected⟩ :=
    IsNoetherianRing.exists_completeOrthogonalIdempotents_forall_connectedSpace_primeSpectrum R
  apply exists_isFinite_to_proj_of_completeOrthogonalIdempotents D.toBase e partition
  intro i
  have := connected i
  obtain ⟨localFamily, _⟩ := exists_representsRelSubPic_baseChange R c ε D h
    (Localization.Away (e i))
  let A := Localization.Away (e i)
  have : Smooth (D.baseChange A).toBase :=
    inferInstanceAs (Smooth (pullback.snd D.toBase (specMap R A)))
  have : IsProper (D.baseChange A).toBase :=
    inferInstanceAs (IsProper (pullback.snd D.toBase (specMap R A)))
  have : GeometricallyConnected (D.baseChange A).toBase :=
    inferInstanceAs (GeometricallyConnected (pullback.snd D.toBase (specMap R A)))
  exact connected_picard_projection (unbounded_base_change h𝔉 _) localFamily

end AlgebraicGeometry.RelPicard

end
