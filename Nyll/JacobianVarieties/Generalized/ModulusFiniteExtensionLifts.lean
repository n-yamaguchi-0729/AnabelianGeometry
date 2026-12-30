/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Topology.FppfFiniteExtensionPoint
public import Nyll.JacobianVarieties.Generalized.PicardZeroGroupSheaf

/-! # Actual representatives of modulus Picard-zero classes over finite extensions -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.GeneralizedJacobian

attribute [local instance] filteredCommGrpHasColimitsOfShape

variable {K : Type u} [Field K] {C E : Scheme.{u}}
  (c : C ⟶ Spec (.of K)) (i : E ⟶ C)

/-- A ground-field point of the Picard-zero sheaf has a representative on a
finite field extension. -/
theorem modulusPicardZero_exists_finiteExtension_representative
    (y : (modulusPicardZeroGroupSheaf c i).obj.obj
      (op (Over.mk (𝟙 (Spec (.of K)))))) :
    ∃ (A : Type u) (_ : Field A) (_ : Algebra K A),
      let t := 𝟙 (Spec (.of K))
      let s := Spec.map (CommRingCat.ofHom (algebraMap K A))
      let g : Over.mk (s ≫ t) ⟶ Over.mk t := Over.homMk s rfl
      Module.Finite K A ∧
        ∃ x : modulusPicardZeroSubgroup c i (Over.mk (s ≫ t)),
          (toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
            (modulusPicardZeroGroupPresheaf c i)).app (op (Over.mk (s ≫ t))) x =
              (modulusPicardZeroGroupSheaf c i).obj.map g.op y := by
  let a := toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
    (modulusPicardZeroGroupPresheaf c i)
  exact Scheme.exists_finiteExtension_preimage_of_fppf_locallySurjective
    (Functor.whiskerRight a (forget CommGrpCat.{u + 1})) (𝟙 (Spec (.of K))) y

end AlgebraicGeometry.GeneralizedJacobian
