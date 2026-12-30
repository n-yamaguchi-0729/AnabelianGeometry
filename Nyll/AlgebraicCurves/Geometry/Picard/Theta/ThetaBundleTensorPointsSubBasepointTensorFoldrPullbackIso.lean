/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundleTensorPointDifferenceTensorPullbackIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundlePullbackRigSectionPullbackIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundleIsoIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedPointDifferenceEquivalence
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicallyTrivialTwistCohomology
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.SchemeTheory.Modules.Invertible.Field

/-! # Evaluation along a list of points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory AlgebraicCurve GoodReductionJacobian SmoothProperCurve

namespace ThetaEvaluation

variable {k : Type u} [Field k] {C : Scheme.{u}} {c : C ⟶ Spec (.of k)}
  {ε : SchemeHomOver (𝟙 _) c} {T : Scheme.{u}} {t : T ⟶ Spec (.of k)}

/-- The factors indexed by the marked points. -/
abbrev factors (M : RigidifiedLineBundle c ε t) (P : List (SchemeHomOver (𝟙 _) c)) :=
  P.foldr (fun p Y => (Scheme.Modules.pullback (rigSection c t p)).obj M.L ⊗ Y) (𝟙_ T.Modules)

theorem evaluation (M : RigidifiedLineBundle c ε t) (N : RigidifiedLineBundle c ε (𝟙 _))
    (P : SchemeHomOver (𝟙 _) c) :
    Nonempty ((Scheme.Modules.pullback (rigSection c t P)).obj
      (M.tensor (N.pullbackAlong ⟨t, Category.comp_id t⟩)).L ≅
      (Scheme.Modules.pullback (rigSection c t P)).obj M.L) :=
  (N.nonempty_pullback_rigSection_pullbackAlong_iso_tensorUnit P t).map fun e =>
    Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ e) ≪≫ ρ_ _

theorem compare (M : RigidifiedLineBundle c ε t) (N : RigidifiedLineBundle c ε (𝟙 _))
    (P : List (SchemeHomOver (𝟙 _) c)) :
    Nonempty (factors (M.tensor (N.pullbackAlong ⟨t, Category.comp_id t⟩)) P ≅ factors M P) := by
  induction P with
  | nil => exact ⟨Iso.refl _⟩
  | cons p P ih => exact ⟨(evaluation M N p).some ⊗ᵢ ih.some⟩

theorem realize [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 _) c) (P : List (SchemeHomOver (𝟙 _) c)) :
    ∃ N : RigidifiedLineBundle c ε (𝟙 _), FibrewiseAlgEquivZero N ∧
      Nonempty (N.L ≅ pointsSubBasepointModule ε P) := by
  obtain ⟨D, ⟨e⟩⟩ := realizePointList ε P
  have i := D.isInvertible_I.isInvertible_invModule.tensor
    ((invertible_marked_ideal ε (𝟙 _)).pow P.length).isInvertible_module
  let N : RigidifiedLineBundle c ε (𝟙 _) :=
    ⟨_, i, Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field k _ (i.pullback _)⟩
  exact ⟨N, N.fibrewiseAlgEquivZero_of_iso_pointsSubBasepointModule P e, ⟨e⟩⟩

end ThetaEvaluation

theorem nonempty_thetaBundle_tensor_pointsSubBasepoint_tensor_foldr_pullback_iso
    (k : Type u) [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g : ℕ)
    (hg : ∀ (k' : Type u) [Field k'] [IsAlgClosed k'] (s : Spec (CommRingCat.of k') ⟶ Spec
      (CommRingCat.of k))
      (L : Type u) [Field L] [Algebra k' L] (M : CurveModel k' L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k' L) (g' : ℕ),
      (∀ D : Divisor k' L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType t]
    (M : RigidifiedLineBundle c ε t) (hM : FibrewiseAlgEquivZero M)
    (Ps : List (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c))
    (N : RigidifiedLineBundle c ε (𝟙 (Spec (CommRingCat.of k)))) (hN : FibrewiseAlgEquivZero N)
    (eN : N.L ≅ pointsSubBasepointModule (a := c) ε Ps)
    (r : ℕ) (hr : 2 * g ≤ r + 1) :
    Nonempty (
      thetaBundle c ε t (M.tensor (N.pullbackAlong ⟨t, Category.comp_id t⟩)) r (r + 1 - g) ⊗
        Ps.foldr (fun P A => (Scheme.Modules.pullback (rigSection c t P)).obj M.L ⊗ A) (𝟙_
          T.Modules) ≅
      thetaBundle c ε t M r (r + 1 - g)) := by
  let f : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id t⟩
  induction Ps generalizing N with
  | nil =>
    let i : (M.tensor (N.pullbackAlong f)).L ≅ M.L :=
      (Iso.refl M.L ⊗ᵢ ((Scheme.Modules.pullback _).mapIso eN ≪≫
        Scheme.Modules.pullbackUnitIso _)) ≪≫ ρ_ _
    exact ⟨ρ_ _ ≪≫ (nonempty_thetaBundle_iso_of_iso c ε t (M.tensor (N.pullbackAlong f)) M i r (r +
      1 - g)).some⟩
  | cons P Ps ih =>
    obtain ⟨Q, hQ, ⟨tail⟩⟩ := ThetaEvaluation.realize ε Ps
    obtain ⟨A, hA, ⟨head⟩⟩ := ThetaEvaluation.realize ε [P]
    let B := M.tensor (Q.pullbackAlong f)
    have split : (M.tensor (N.pullbackAlong f)).L ≅ (B.tensor (A.pullbackAlong f)).L := by
      let i : N.L ≅ Q.L ⊗ A.L :=
        eN ≪≫ β_ _ _ ≪≫ (tail.symm ⊗ᵢ ((ρ_ _).symm ≪≫ head.symm))
      exact (Iso.refl M.L ⊗ᵢ ((Scheme.Modules.pullback _).mapIso i ≪≫
        Scheme.Modules.pullbackTensorObjIso _ _ _)) ≪≫ (α_ _ _ _).symm
    obtain ⟨e⟩ := nonempty_thetaBundle_iso_of_iso c ε t
      (M.tensor (N.pullbackAlong f)) (B.tensor (A.pullbackAlong f)) split r (r + 1 - g)
    obtain ⟨atP⟩ := ThetaEvaluation.evaluation M Q P
    obtain ⟨drop⟩ := nonempty_thetaBundle_tensor_pointSubBasepoint_tensor_pullback_iso
      k c ε h𝔉 g hg B (hM.tensor (hQ.pullback f)) P A hA (head ≪≫ ρ_ _) r hr
    exact ⟨(α_ _ _ _).symm ≪≫ (((e ⊗ᵢ atP.symm) ≪≫ drop) ⊗ᵢ Iso.refl _) ≪≫ (ih Q hQ tail).some⟩

end AlgebraicGeometry.RelPicard

end
