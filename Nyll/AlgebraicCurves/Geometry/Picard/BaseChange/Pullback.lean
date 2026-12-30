/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver

/-! # Inverse image along a pointed morphism of curves

The square of rigidifying sections and the square over each field-valued point
give the two bundle comparisons. The latter is the slice restriction of the
map between test families.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C C' T T' : Scheme.{u}}
  {c : C ⟶ Spec (.of R)} {c' : C' ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {ε' : SchemeHomOver (𝟙 (Spec (.of R))) c'}
  (f : C' ⟶ C) (hf : f ≫ c = c') (hε : ε'.val ≫ f = ε.val)

include hε in
theorem rigSection_curveChange (t : T ⟶ Spec (.of R)) :
    rigSection c' t ε' ≫ curveChange f hf t = rigSection c t ε := by
  apply pullback.hom_ext
  · rw [Category.assoc, curveChange_to_curve, rigSection, rigSection, pullback.lift_fst_assoc,
      pullback.lift_fst, Category.assoc, hε]
  · rw [Category.assoc, curveChange_snd, rigSection, rigSection, pullback.lift_snd,
      pullback.lift_snd]

variable {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)}

namespace RigidifiedLineBundle

/-- Base change of the curve. -/
def pullbackCurve (M : RigidifiedLineBundle c ε t) : RigidifiedLineBundle c' ε' t :=
  M.pullbackSquare (curveChange f hf t) (𝟙 T)
    ((rigSection_curveChange f hf hε t).trans (Category.id_comp _).symm)

theorem pullbackCurve_congr {M M' : RigidifiedLineBundle c ε t} (h : Nonempty (M.L ≅ M'.L)) :
    Nonempty ((M.pullbackCurve f hf hε).L ≅ (M'.pullbackCurve f hf hε).L) :=
  h.map (Scheme.Modules.pullback (curveChange f hf t)).mapIso

/-- Comparison of the two pullbacks of the curve. -/
def pullbackCurvePullbackAlongIso (M : RigidifiedLineBundle c ε t) (ψ : SchemeHomOver t' t) :
    ((M.pullbackCurve f hf hε).pullbackAlong ψ).L ≅
      ((M.pullbackAlong ψ).pullbackCurve f hf hε).L :=
  Stacks.Cech.pullbackSquareIso _ _ _ _ (curveChange_baseChangeSnd f hf ψ).symm M.L

/-- Identification of the pulled-back unit. -/
def unitPullbackCurveIso (t : T ⟶ Spec (.of R)) :
    ((unit (c := c) (ε := ε) t).pullbackCurve f hf hε).L ≅ (unit (c := c') (ε := ε') t).L :=
  Scheme.Modules.pullbackUnitIso (curveChange f hf t)

end RigidifiedLineBundle

theorem FibrewiseAlgEquivZero.pullbackCurve {M : RigidifiedLineBundle c ε t}
    (hM : FibrewiseAlgEquivZero M) : FibrewiseAlgEquivZero (M.pullbackCurve f hf hε) := by
  intro k _ _ s
  let a : SchemeHomOver (pullback.snd c' t) (pullback.snd c t) :=
    ⟨curveChange f hf t, curveChange_snd f hf t⟩
  let b := fibreRestrictAlong s _ _ a
  exact IsAlgEquivZero.of_iso
    (Stacks.Cech.pullbackSquareIso _ _ _ _
      (fibreRestrictAlong_cartesian s _ _ a).w M.L)
    ((hM k s).pullback b.val b.property)

end AlgebraicGeometry.RelPicard
