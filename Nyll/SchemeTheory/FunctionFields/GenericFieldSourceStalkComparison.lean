/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk

/-! # Stalk coefficients for two generic field sources -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups

universe u

/-- A field-source triangle on the original integral scheme determines the
same coefficient triangle on each actual stalk. -/
theorem genericFieldSourceStalk_algebraMap_comp
    {F K : Type u} [Field F] [Field K] [Algebra F K]
    {X : Scheme.{u}} [IsIntegral X]
    (p : Spec (.of F) ⟶ X) (q : Spec (.of K) ⟶ X)
    [IsDominant p] [IsPreimmersion p] [IsDominant q] [IsPreimmersion q]
    (h : Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ p = q) (x : X) :
    let A := X.presheaf.stalk x
    let f := @algebraMap A F _ _ (genericFieldSourceStalkAlgebra p x)
    let g := @algebraMap A K _ _ (genericFieldSourceStalkAlgebra q x)
    (algebraMap F K).comp f = g := by
  intro A f g
  have hf : Spec.map (CommRingCat.ofHom f) ≫ X.fromSpecStalk x = p :=
    genericFieldSourceStalkMap_fromSpecStalk p x
  have hg : Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x = q :=
    genericFieldSourceStalkMap_fromSpecStalk q x
  have hcomp : CommRingCat.ofHom ((algebraMap F K).comp f) = CommRingCat.ofHom g := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    calc
      _ = Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫
          (Spec.map (CommRingCat.ofHom f) ≫ X.fromSpecStalk x) := by
        rw [← Category.assoc]
        exact congrArg (fun r => r ≫ X.fromSpecStalk x)
          (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom (algebraMap F K)))
      _ = q := (congrArg (fun r => Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ r) hf).trans h
      _ = _ := hg.symm
  exact congrArg CommRingCat.Hom.hom hcomp

end EtaleFundamentalGroups
