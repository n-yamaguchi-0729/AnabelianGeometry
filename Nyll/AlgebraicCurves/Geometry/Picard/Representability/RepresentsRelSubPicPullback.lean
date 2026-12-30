/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation

public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf

/-! # The action of curve pullback on the universal Picard class -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

noncomputable section

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
  (f : C' ⟶ C) (hf : f ≫ c = c') (hε : ε'.val ≫ f = ε.val)

namespace RepresentsRelSubPic

variable {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
  (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D')

/-- Evaluate the curve operation on the universal point. -/
def pullbackHom : SchemeHomOver D.toBase D'.toBase :=
  h'.classify D.toBase (h.poincare.pullbackCurve f hf hε)
    (FibrewiseAlgEquivZero.pullbackCurve f hf hε h.poincare_mem)

/-- A comparison at an arbitrary point works for both classification and the origin. -/
theorem pullbackHom_at {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (a : SchemeHomOver t D.toBase) {M : RigidifiedLineBundle c ε t}
    (e : Nonempty ((h.poincare.pullbackAlong a).L ≅ M.L)) :
    Nonempty ((h'.poincare.pullbackAlong (postComp (pullbackHom f hf hε h h') a)).L ≅
      (M.pullbackCurve f hf hε).L) := by
  obtain ⟨i⟩ := h'.classify_at D.toBase (h.poincare.pullbackCurve f hf hε)
    (FibrewiseAlgEquivZero.pullbackCurve f hf hε h.poincare_mem) a
  obtain ⟨j⟩ := RigidifiedLineBundle.pullbackCurve_congr f hf hε
    (M := h.poincare.pullbackAlong a) (M' := M) e
  exact ⟨i ≪≫ h.poincare.pullbackCurvePullbackAlongIso f hf hε a ≪≫ j⟩

theorem postComp_pullbackHom_classify {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M : RigidifiedLineBundle c ε t) (hM : (algEquivZeroCut c ε).P t M) :
    postComp (pullbackHom f hf hε h h') (h.classify t M hM) =
      h'.classify t (M.pullbackCurve f hf hε) (FibrewiseAlgEquivZero.pullbackCurve f hf hε hM) := by
  exact h'.classify_unique t _ _ _
    (pullbackHom_at f hf hε h h' _ (M := M) (h.classify_spec t M hM))

theorem pullbackHom_unique (g : SchemeHomOver D.toBase D'.toBase)
    (hg : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t)
      (hM : (algEquivZeroCut c ε).P t M),
      postComp g (h.classify t M hM) =
        h'.classify t (M.pullbackCurve f hf hε) (FibrewiseAlgEquivZero.pullbackCurve f hf hε hM)) :
    g = pullbackHom f hf hε h h' := by
  have eq := hg D.toBase h.poincare h.poincare_mem
  rw [h.classify_poincare] at eq
  exact Subtype.ext ((Category.id_comp g.val).symm.trans (congrArg Subtype.val eq))

theorem zeroSection_pullbackHom :
    D.zeroSection ≫ (pullbackHom f hf hε h h').val = D'.zeroSection := by
  let z : SchemeHomOver (𝟙 _) D.toBase := ⟨D.zeroSection, D.zeroSection_toBase⟩
  obtain ⟨i⟩ := pullbackHom_at f hf hε h h' z
    (M := RigidifiedLineBundle.unit (c := c) (ε := ε) (𝟙 _)) h.zero
  obtain ⟨j⟩ := h'.zero
  exact congrArg Subtype.val (h'.ext_of_iso (𝟙 _) (postComp (pullbackHom f hf hε h h') z)
    ⟨D'.zeroSection, D'.zeroSection_toBase⟩
    ⟨i ≪≫ RigidifiedLineBundle.unitPullbackCurveIso f hf hε _ ≪≫ j.symm⟩)

theorem existsUnique_pullbackHom :
    ∃! fstar : SchemeHomOver D.toBase D'.toBase,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t)
        (hM : (algEquivZeroCut c ε).P t M),
        postComp fstar (h.classify t M hM) =
          h'.classify t (M.pullbackCurve f hf hε)
            (FibrewiseAlgEquivZero.pullbackCurve f hf hε hM) :=
  ⟨pullbackHom f hf hε h h', fun t M hM => postComp_pullbackHom_classify f hf hε h h' t M hM,
    fun g hg => pullbackHom_unique f hf hε h h' g hg⟩

end RepresentsRelSubPic

end AlgebraicGeometry.RelPicard

end
