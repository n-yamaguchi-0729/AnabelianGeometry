/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AjFamilyFibreIso
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut

/-! # Point differences and their tensor products -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

variable {k : Type u} [Field k] {A : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of k)}
  [IsSeparated a] [SmoothOfRelativeDimension 1 a] [GeometricallyIntegral a]
  [LocallyOfFiniteType a]

theorem IsAlgEquivZero.of_iso_pointSubBasepoint
    (P ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) {L : A.Modules}
    (e : (Scheme.Modules.pullback (pullback.fst a (𝟙 _))).obj L
        ≅ pointSubBasepointModule (a := a) P ε) :
    IsAlgEquivZero a L := by
  obtain ⟨atP⟩ := nonempty_ajFamily_fibre_iso (a := a) ε P
  obtain ⟨atOrigin⟩ := nonempty_ajFamily_fibre_iso (a := a) ε ε
  have regular := RelEffCartierDiv.isInvertible_I (RelEffCartierDiv.ofPoint a ε.val ε.property)
  obtain ⟨cancel⟩ := Scheme.IdealSheafData.IsInvertible.nonempty_invModule_tensor_module_iso regular
  exact ⟨A, a, inferInstance, inferInstance, ajFamily (a := a) ε, isInvertible_ajFamily (a := a) ε,
    ε, P, ⟨atOrigin ≪≫ cancel⟩, ⟨atP ≪≫ e.symm⟩⟩

theorem isAlgEquivZero_pointSubBasepoint
    (P ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) :
    IsAlgEquivZero a ((Scheme.Modules.pullback (toProdSpec a)).obj (pointSubBasepointModule
      (a := a) P ε)) :=
  IsAlgEquivZero.of_iso_pointSubBasepoint P ε (fstPullbackToProdSpecPullbackIso a _)

private theorem normalizedPointSum (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a)
    (Ps : List (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a)) :
    IsAlgEquivZero a ((Scheme.Modules.pullback (toProdSpec a)).obj
      (pointsSubBasepointModule ε Ps)) := by
  induction Ps with
  | nil =>
    rw [pointsSubBasepointModule_nil]
    exact IsAlgEquivZero.of_iso (Scheme.Modules.pullbackTensorUnitObjIso _).symm
      (IsAlgEquivZero.tensorUnit a)
  | cons P Ps tail =>
    rw [pointsSubBasepointModule_cons]
    apply IsAlgEquivZero.of_iso (Scheme.Modules.pullbackTensorObjIso _ _ _).symm
    exact (isAlgEquivZero_pointSubBasepoint P ε).tensor tail

theorem IsAlgEquivZero.of_iso_pointsSubBasepoint
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) (Ps : List (SchemeHomOver (𝟙 (Spec
      (CommRingCat.of k))) a))
    {L : A.Modules}
    (e : (Scheme.Modules.pullback (pullback.fst a (𝟙 _))).obj L ≅ pointsSubBasepointModule (a :=
      a) ε Ps) :
    IsAlgEquivZero a L :=
  IsAlgEquivZero.of_fst_pullback_iso e (normalizedPointSum ε Ps)

end AlgebraicGeometry.RelPicard
