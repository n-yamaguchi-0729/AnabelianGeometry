/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalencePointDifference
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackOfPoint
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackFoldrTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoTensorUnitLocalRing
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcGluing

/-! # Specialization of the Poincaré bundle at a difference of points -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace JacobianVarieties.Picard.Proofs.LocalPointClass.Ws50OfptClassify

section Fibre

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} (c : C ⟶ Spec (.of R))
  [IsSeparated c] (t : T ⟶ Spec (.of R)) {k : Type u} [Field k] (s : Spec (.of k) ⟶ T)

/-- Restrict a marked section to the geometric curve. -/
def mark (v : SchemeHomOver t c) : SchemeHomOver (𝟙 _) (pullback.snd c (s ≫ t)) :=
  ⟨graphOver c (s ≫ v.val) (by rw [Category.assoc, v.property]), graphOver_snd _ _ _⟩

/-- Projection from the product chart on the geometric fibre. -/
abbrev chart : pullback (pullback.snd c (s ≫ t)) (𝟙 _) ⟶ pullback c t :=
  pullback.fst _ _ ≫ baseChangeSnd c (⟨s, rfl⟩ : SchemeHomOver (s ≫ t) t)

/-- First specialize the relative divisor, then identify the graph of the resulting section. -/
theorem chartIdeal (v : SchemeHomOver t c) :
    (RelEffCartierDiv.ofPoint c v.val v.property).I.comap (chart c t s) =
      (RelEffCartierDiv.ofPoint (pullback.snd c (s ≫ t))
        (mark c t s v).val (mark c t s v).property).I := by
  let a := pullback.snd c (s ≫ t)
  let z := mark c t s v
  have restricted : (RelEffCartierDiv.ofPoint c v.val v.property).I.comap
      (baseChangeSnd c (⟨s, rfl⟩ : SchemeHomOver (s ≫ t) t)) = z.val.ker :=
    congrArg RelEffCartierDiv.I (RelEffCartierDiv.pullbackAlong_ofPoint c v.val v.property s
      (rfl : s ≫ t = s ≫ t))
  have : IsClosedImmersion z.val :=
    isClosedImmersion_graphOver c (s ≫ v.val) (show (s ≫ v.val) ≫ c = s ≫ t by rw [Category.assoc,
      v.property])
  have square : IsPullback (graphOver a z.val z.property) (𝟙 _) (pullback.fst a (𝟙 _)) z.val :=
    IsPullback.of_vert_isIso ⟨(graphOver_fst _ _ _).trans (Category.id_comp _).symm⟩
  unfold chart
  rw [Scheme.IdealSheafData.comap_comp, restricted]
  exact (Stacks.Hilbert.ker_of_isPullback square).symm

omit [IsSeparated c] in
/-- A check on the product with the field spectrum suffices on the original fibre. -/
theorem fibreCheck (L : (pullback c t).Modules)
    (h : IsAlgEquivZero (pullback.snd c (s ≫ t))
      ((Scheme.Modules.pullback (baseChangeSnd c (⟨s, rfl⟩ : SchemeHomOver (s ≫ t) t))).obj L)) :
    IsAlgEquivZero (fibreAt c t s) ((Scheme.Modules.pullback (pullback.fst
      (pullback.snd c t) s)).obj L) :=
  (h.pullback _ (fibreIso_hom_snd c t s (s ≫ t) rfl)).of_iso
    ((Scheme.Modules.pullbackComp _ _).app L ≪≫
      (Scheme.Modules.pullbackCongr (fibreIso_hom_baseChangeSnd c t s (s ≫ t) rfl)).app L)

end Fibre

end JacobianVarieties.Picard.Proofs.LocalPointClass.Ws50OfptClassify

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.LocalPointClass.Ws50OfptClassify
  (mark chart chartIdeal fibreCheck)

theorem exists_poincare_pullback_iso_points_difference_of_isLocalRing
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {D : RelativePic0Designation R c} (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {A : Type u} [CommRing A] [IsLocalRing A] (tA : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of
      R))
    (v₁ v₂ : SchemeHomOver tA c) :
    ∃ s₀ : SchemeHomOver tA D.toBase, Nonempty ((h.poincare.pullbackAlong s₀).L ≅
      (RelEffCartierDiv.ofPoint c v₁.val v₁.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c v₂.val
        v₂.property).idealModule) := by
  let D₁ := RelEffCartierDiv.ofPoint c v₁.val v₁.property
  let D₂ := RelEffCartierDiv.ofPoint c v₂.val v₂.property
  have line := D₁.isInvertible_I.isInvertible_invModule.tensor D₂.isInvertible_I.isInvertible_module
  let M : RigidifiedLineBundle c ε tA := ⟨D₁.lineBundle ⊗ D₂.idealModule, line,
    (line.pullback (rigSection c tA ε)).nonempty_iso_tensorUnit_of_isLocalRing⟩
  suffices ok : FibrewiseAlgEquivZero M from ⟨h.classify tA M ok, h.classify_spec tA M ok⟩
  intro k _ _ s
  let a := pullback.snd c (s ≫ tA)
  have : SmoothOfRelativeDimension 1 a := SmoothOfRelativeDimension.pullback_snd 1 c _
  let W (v : SchemeHomOver tA c) :=
    RelEffCartierDiv.ofPoint a (mark c tA s v).val (mark c tA s v).property
  have pos := Scheme.Modules.TwistComparison.both (chart c tA s)
    D₁.isInvertible_I (W v₁).isInvertible_I (chartIdeal c tA s v₁)
  have neg := Scheme.Modules.TwistComparison.both (chart c tA s)
    D₂.isInvertible_I (W v₂).isInvertible_I (chartIdeal c tA s v₂)
  obtain ⟨e⟩ := Scheme.Modules.TwistComparison.pair (chart c tA s) pos.1 neg.2
  apply fibreCheck c tA s M.L
  exact IsAlgEquivZero.of_iso_pointSubBasepoint (mark c tA s v₁) (mark c tA s v₂)
    ((Scheme.Modules.pullbackComp _ _).app M.L ≪≫ e)

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
