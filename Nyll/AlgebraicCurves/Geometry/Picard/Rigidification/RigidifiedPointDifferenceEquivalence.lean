/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.RelativeDivisorAlgebraicEquivalenceTwistModuleFibre
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqProdKerGraph

/-! # Normalizing point sums over a field -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory

variable {k : Type u} [Field k] {C : Scheme.{u}} {c : C ⟶ Spec (.of k)}
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  {ε : SchemeHomOver (𝟙 _) c}

omit [GeometricallyIntegral c] in
theorem realizePointList (ε : SchemeHomOver (𝟙 _) c) (P : List (SchemeHomOver (𝟙 _) c)) :
    ∃ D : RelEffCartierDiv c P.length (𝟙 _), Nonempty
      (D.lineBundle ⊗ (sectionIdeal c ε
        (𝟙 _) ^ P.length).module ≅ pointsSubBasepointModule ε P) := by
  let u := fun i => (P.get i).val
  have hu : ∀ i, u i ≫ c = 𝟙 _ := fun i => (P.get i).property
  obtain ⟨D, hD⟩ := RelEffCartierDiv.exists_I_eq_prodKerGraph u hu
  refine ⟨D, ?_⟩
  have e := nonempty_invModule_prodKerGraph_tensor_module_pow_iso_pointsSubBasepointModule ε u hu
  change Nonempty ((prodKerGraph c u hu).invModule ⊗
    ((RelEffCartierDiv.ofPoint c ε.val ε.property).I ^ P.length).module ≅
    pointsSubBasepointModule ε (List.ofFn P.get)) at e
  rw [List.ofFn_get, ← hD, ← sectionIdeal_basePoint ε] at e
  exact e

theorem RigidifiedLineBundle.fibrewiseAlgEquivZero_of_iso_pointsSubBasepointModule
    (N : RigidifiedLineBundle c ε (𝟙 _)) (Ps : List (SchemeHomOver (𝟙 _) c))
    (e : N.L ≅ pointsSubBasepointModule ε Ps) : FibrewiseAlgEquivZero N := by
  obtain ⟨D, ⟨i⟩⟩ := realizePointList ε Ps
  let iden : D.twistModule c ε ≅ N.L :=
    Scheme.Modules.rigidifyMapIso _ _ (i ≪≫ e.symm) ≪≫
      (RigidifiedLineBundle.nonempty_ofInvertible_iso_of_rigidified N).some
  intro K _ _ s
  exact (D.isAlgEquivZero_twistModule_fibre c ε K s).of_iso
    ((Scheme.Modules.pullback _).mapIso iden)

end AlgebraicGeometry.RelPicard

end
