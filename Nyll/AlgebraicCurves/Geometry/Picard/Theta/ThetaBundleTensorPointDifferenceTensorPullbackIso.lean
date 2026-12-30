/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicallyTrivialTwistCohomology
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIsoPointDifferenceModule
import Nyll.AlgebraicCurves.Geometry.Picard.Theta.InvertibleThetaBundle
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.DeterminantSectionTwistPullback
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.SubsingletonH1FinrankH0FibreModule
import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundlePullbackRigSectionPullbackIsoTensorUnit
import Nyll.AlgebraicCurves.Geometry.Picard.PullbackSectionIdealPowModuleIso
import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso
import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDualTensor
import Nyll.SchemeTheory.Modules.Invertible.Determinant
import Nyll.SchemeTheory.Modules.Invertible.Field
import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Evaluation of the theta line after translation by a point difference

Start with the translated family twisted by one extra copy of the base point.
Removing the base point or the moving point gives the two required determinants.
The pairing of their duals is determined by uniqueness of tensor inverses.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open AlgebraicCurve GoodReductionJacobian SmoothProperCurve

private theorem dualCancel {X : Scheme.{u}} {A B F : X.Modules}
    (a : Scheme.Modules.IsInvertible A) (b : Scheme.Modules.IsInvertible B)
    (relation : B ≅ A ⊗ F) :
    Nonempty (Scheme.Modules.tensorDual B ⊗ F ≅ Scheme.Modules.tensorDual A) := by
  obtain ⟨pair⟩ := b.dual.2
  have p : A ⊗ (Scheme.Modules.tensorDual B ⊗ F) ≅ 𝟙_ _ :=
    whiskerLeftIso A (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso relation.symm _ ≪≫ pair
  exact (a.dualIsoOfPairing p).map Iso.symm

section

variable {k : Type u} [Field k] {C T : Scheme.{u}} {c : C ⟶ Spec (.of k)}
  [IsSeparated c] [SmoothOfRelativeDimension 1 c] {ε : SchemeHomOver (𝟙 _) c}
  {t : T ⟶ Spec (.of k)}

private theorem differenceOnTest (P : SchemeHomOver (𝟙 _) c)
    (N : RigidifiedLineBundle c ε (𝟙 _)) (iso : N.L ≅ pointSubBasepointModule P ε)
    (u : SchemeHomOver t (𝟙 (Spec (.of k)))) :
    Nonempty ((N.pullbackAlong u).L ≅
      (sectionIdeal c P t).invModule ⊗ (sectionIdeal c ε t).module) := by
  have left := nonempty_pullback_sectionTwist_iso k c P u 1
  have right := nonempty_pullback_sectionIdeal_pow_module_iso k c ε u 1
  change Nonempty ((Scheme.Modules.pullback (baseChangeSnd c u)).obj (sectionIdeal c P
    (𝟙 _) ^ 1).invModule ≅
    (sectionIdeal c P t ^ 1).invModule) at left
  rw [pow_one, pow_one, sectionIdeal_basePoint] at left right
  exact ⟨(Scheme.Modules.pullback _).mapIso iso ≪≫ Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    (left.some ⊗ᵢ right.some)⟩

private theorem evaluateTwist (M : RigidifiedLineBundle c ε t)
    (Q : SchemeHomOver (𝟙 _) c) (r : ℕ) :
    Nonempty ((Scheme.Modules.pullback (rigSection c t Q)).obj (M.L ⊗ sectionTwist c ε t r) ≅
      (Scheme.Modules.pullback (rigSection c t Q)).obj M.L) := by
  let u : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id _⟩
  have line := invertible_marked_twist ε (𝟙 (Spec (.of k))) r
  let W : RigidifiedLineBundle c ε (𝟙 _) :=
    ⟨_, line, Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field k _ (line.pullback _)⟩
  obtain ⟨i⟩ := W.nonempty_pullback_rigSection_pullbackAlong_iso_tensorUnit Q t
  obtain ⟨j⟩ := nonempty_pullback_sectionTwist_iso k c ε u r
  let F := Scheme.Modules.pullback (rigSection c t Q)
  exact ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    whiskerLeftIso (F.obj M.L) (F.mapIso j.symm ≪≫ i) ≪≫ ρ_ _⟩

end

theorem nonempty_thetaBundle_tensor_pointSubBasepoint_tensor_pullback_iso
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
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (N : RigidifiedLineBundle c ε (𝟙 (Spec (CommRingCat.of k)))) (hN : FibrewiseAlgEquivZero N)
    (eN : N.L ≅ pointSubBasepointModule (a := c) P ε)
    (r : ℕ) (hr : 2 * g ≤ r + 1) :
    Nonempty (
      thetaBundle c ε t (M.tensor (N.pullbackAlong ⟨t, Category.comp_id t⟩)) r (r + 1 - g) ⊗
        (Scheme.Modules.pullback (rigSection c t P)).obj M.L ≅
      thetaBundle c ε t M r (r + 1 - g)) := by
  let u : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id _⟩
  let B := M.tensor (N.pullbackAlong u)
  let F := B.L ⊗ sectionTwist c ε t (r + 1)
  let R := sectionTwist c ε t r
  let E := sectionIdeal c ε t
  let I := sectionIdeal c P t
  have e := invertible_marked_ideal ε t
  have i := invertible_marked_ideal P t
  have line := B.isInvertible.tensor (invertible_marked_twist ε t (r + 1))
  obtain ⟨split⟩ := (e.pow r).nonempty_mul_invModule_iso_tensor e
  have add : F ≅ B.L ⊗ (R ⊗ E.invModule) :=
    whiskerLeftIso B.L (eqToIso (congrArg Scheme.IdealSheafData.invModule (pow_succ E r)) ≪≫ split)
  have dropE : F ⊗ E.module ≅ B.L ⊗ R :=
    whiskerRightIso (add ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ e.nonempty_module_tensor_invModule_iso.2.some ≪≫ ρ_ _
  obtain ⟨difference⟩ := differenceOnTest P N eN u
  have reduce : (I.invModule ⊗ E.module) ⊗ E.invModule ≅ I.invModule :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ e.nonempty_module_tensor_invModule_iso.1.some ≪≫ ρ_ _
  have exchange : F ≅ (M.L ⊗ R) ⊗ I.invModule :=
    add ≪≫ whiskerRightIso (whiskerLeftIso M.L difference) _ ≪≫
      Scheme.Modules.tensorTensorTensorComm _ _ _ _ ≪≫ whiskerLeftIso _ reduce
  have dropP : F ⊗ I.module ≅ M.L ⊗ R :=
    whiskerRightIso exchange _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ i.nonempty_module_tensor_invModule_iso.2.some ≪≫ ρ_ _
  have trivial : FibrewiseAlgEquivZero B := hM.tensor (hN.pullback u)
  have ranks := subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero
    k c ε g hg (t := t)
  have a := ranks M hM r hr
  have b := ranks B trivial r hr
  have large := ranks B trivial (r + 1) (by omega)
  rw [show r + 1 + 1 - g = r + 1 - g + 1 by omega] at large
  let n := r + 1 - g
  let D := Scheme.Modules.pushforward (pullback.snd c t) ⋙
    Scheme.Modules.sheafifiedExteriorPower T n
  have compare := nonempty_det_pushforward_iso_det_pushforward_tensor_idealOfSection_tensor_pullback
    k c ε h𝔉 t
  obtain ⟨atE⟩ := compare (rigSection c t ε) (pullback.lift_snd _ _ _) F line n
    (forall_subsingleton_H1_and_finrank_H0_fibreModule_of_iso c t dropE.symm n b) large
  obtain ⟨atP⟩ := compare (rigSection c t P) (pullback.lift_snd _ _ _) F line n
    (forall_subsingleton_H1_and_finrank_H0_fibreModule_of_iso c t dropP.symm n a) large
  obtain ⟨evalE⟩ := evaluateTwist B ε (r + 1)
  obtain ⟨evalP⟩ := evaluateTwist B P (r + 1)
  obtain ⟨constant⟩ := N.nonempty_pullback_rigSection_pullbackAlong_iso_tensorUnit P t
  let V := (Scheme.Modules.pullback (rigSection c t P)).obj M.L
  have value : (Scheme.Modules.pullback (rigSection c t P)).obj F ≅ V :=
    evalP ≪≫ Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ whiskerLeftIso V constant ≪≫ ρ_ _
  have relation : D.obj (B.L ⊗ R) ≅ D.obj (M.L ⊗ R) ⊗ V :=
    (atE ≪≫ (D.mapIso dropE ⊗ᵢ (evalE ≪≫ B.rigidified.some)) ≪≫ ρ_ _).symm ≪≫
      atP ≪≫ (D.mapIso dropP ⊗ᵢ value)
  exact dualCancel
    (Scheme.Modules.isInvertible_det_of_isLocallyFreeOfRank
      (locallyFree_twistedPicardBundle k c ε h𝔉 M r n a))
    (Scheme.Modules.isInvertible_det_of_isLocallyFreeOfRank
      (locallyFree_twistedPicardBundle k c ε h𝔉 B r n b)) relation

end AlgebraicGeometry.RelPicard
