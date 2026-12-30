/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusResidue

/-! # The literal affine marking and its native scheme residue evaluation -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory AlgebraicCurve.Modulus

namespace AlgebraicGeometry

/-- Evaluation of sections along the original field-valued mark is residue
evaluation at its actual center, through the ground-field embedding. -/
theorem residueBase_affineMarkedSectionEvaluation
    {K : Type u} [Field K] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of K)) (σ : Spec (.of K) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    (U : X.Opens) (hU : ⊤ ≤ σ ⁻¹ᵁ U) (x : Spec (.of K)) (a : Γ(X, U)) :
    residueBase c (σ x) ((σ.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso (.of K)).hom) a) =
      X.evaluation U (σ x) (hU (by trivial)) a := by
  let S := Spec (CommRingCat.of K)
  let γ := Scheme.ΓSpecIso (CommRingCat.of K)
  let hx : σ x ∈ U := hU (by trivial)
  let eval := σ.appLE U ⊤ hU ≫ γ.hom
  have hTop : c.appTop ≫ σ.appTop = 𝟙 Γ(S, ⊤) := by
    rw [← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop]
  have hBase : CommRingCat.ofHom (residueBase c (σ x)) ≫ σ.residueFieldMap x =
      γ.inv ≫ S.Γevaluation x := by
    change (γ.inv ≫ c.appTop ≫ X.Γevaluation (σ x)) ≫ σ.residueFieldMap x =
      γ.inv ≫ S.Γevaluation x
    calc
      (γ.inv ≫ c.appTop ≫ X.Γevaluation (σ x)) ≫ σ.residueFieldMap x =
          γ.inv ≫ (c.appTop ≫ σ.appTop) ≫ S.Γevaluation x := by
        simp only [Category.assoc, Scheme.Γevaluation_naturality]
        rfl
      _ = γ.inv ≫ S.Γevaluation x := by rw [hTop, Category.id_comp]
  have hResidue : X.evaluation U (σ x) hx ≫ σ.residueFieldMap x =
      σ.appLE U ⊤ hU ≫ S.Γevaluation x := by
    calc
      X.evaluation U (σ x) hx ≫ σ.residueFieldMap x = σ.app U ≫ S.evaluation (σ ⁻¹ᵁ U) x hx :=
        Scheme.evaluation_naturality σ x hx
      _ = σ.appLE U ⊤ hU ≫ S.Γevaluation x := by
        let i : (⊤ : S.Opens) ⟶ σ ⁻¹ᵁ U := homOfLE hU
        have hGerm : S.presheaf.map i.op ≫ S.presheaf.germ ⊤ x trivial =
            S.presheaf.germ (σ ⁻¹ᵁ U) x hx := S.presheaf.germ_res i x trivial
        have hRestriction : S.presheaf.map i.op ≫ S.Γevaluation x =
            S.evaluation (σ ⁻¹ᵁ U) x hx :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (fun f => f ≫ S.residue x) hGerm)
        change σ.app U ≫ S.evaluation (σ ⁻¹ᵁ U) x hx =
          (σ.app U ≫ S.presheaf.map i.op) ≫ S.Γevaluation x
        rw [Category.assoc, hRestriction]
  have hEq : eval ≫ CommRingCat.ofHom (residueBase c (σ x)) ≫ σ.residueFieldMap x =
      X.evaluation U (σ x) hx ≫ σ.residueFieldMap x := by
    rw [hBase, hResidue]
    simp only [eval, Category.assoc, Iso.hom_inv_id_assoc]
  apply (σ.residueFieldMap x).hom.injective
  exact congrArg (fun f : Γ(X, U) ⟶ S.residueField x => f a) hEq

end AlgebraicGeometry
