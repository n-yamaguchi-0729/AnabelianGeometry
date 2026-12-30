/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso

/-! # Relative paths and composition -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

private theorem conjugation_eqToIso_point
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] {x y : Spec (.of Ω) ⟶ S}
    (h : x = y) (v : π₁ᵉᵗ(x)) : continuousConjAut (eqToIso (congrArg fiber h)) v = h ▸ v := by
  subst y
  rfl

/-- Transporting a relative path along the composite comparison preserves
its evaluation on the original geometric fundamental group. -/
theorem relativePath_apply_of_factorization
    {W X S : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [Field Λ]
    (a : W ⟶ S) (j : W ⟶ X) (b : X ⟶ S) (h : a = j ≫ b)
    (x : Spec (.of Ω) ⟶ W) (y : Spec (.of Λ) ⟶ S)
    (t : fiber (x ≫ a) ≅ fiber y) :
    let he : (x ≫ j) ≫ b = x ≫ a :=
      (Category.assoc x j b).trans (congrArg (x ≫ ·) h.symm)
    let t' := eqToIso (congrArg fiber he) ≪≫ t
    ∀ v : π₁ᵉᵗ(x),
      continuousConjAut t' (fundamentalGroupHom b (x ≫ j) (fundamentalGroupHom j x v)) =
        continuousConjAut t (fundamentalGroupHom a x v) := by
  subst a
  intro he t' v
  have hcomp : continuousConjAut (eqToIso (congrArg fiber he))
        (fundamentalGroupHom b (x ≫ j) (fundamentalGroupHom j x v)) =
      fundamentalGroupHom (j ≫ b) x v := by
    rw [conjugation_eqToIso_point he]
    have hp := pointedFundamentalGroupHom_comp j b x (x ≫ j) (x ≫ (j ≫ b)) rfl he
    have hv := DFunLike.congr_fun hp v
    change pointedFundamentalGroupHom b (x ≫ j) (x ≫ (j ≫ b)) he
      (fundamentalGroupHom j x v) = fundamentalGroupHom (j ≫ b) x v at hv
    rw [pointedFundamentalGroupHom_apply] at hv
    exact hv
  change (eqToIso (congrArg fiber he) ≪≫ t).conjAut
    (fundamentalGroupHom b (x ≫ j) (fundamentalGroupHom j x v)) = _
  rw [Iso.trans_conjAut]
  exact congrArg (continuousConjAut t) hcomp

end AlgebraicGeometry.FiniteEtale
