/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison

/-! # Scalar extension of the Galois map at a specified field point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- If the upper field point maps to the scalar extension of the lower
point, the pushed-forward section is the restriction of the lower point's
section for a compatible fibre comparison. -/
theorem exists_repointedFieldPointGaloisHom_pushforward_restrictScalars
    (E F κ Ω : Type u) [Field E] [Field F] [Field κ] [Field Ω]
    [Algebra E F] [Algebra E κ] [Algebra F κ] [IsScalarTower E F κ]
    [IsSepClosure E κ] [IsSepClosure F κ] [IsSepClosed κ] [IsSepClosed Ω]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (r : Y ⟶ X)
    (x : Spec (.of E) ⟶ X) (w : Spec (.of F) ⟶ Y) (hw : w ≫ r = ξ E F ≫ x)
    (z : Spec (.of Ω) ⟶ Y) (y : Spec (.of Ω) ⟶ X) (hz : z ≫ r = y)
    (s : fiber (ξ F κ ≫ w) ≅ fiber z) :
    ∃ t : fiber (ξ E κ ≫ x) ≅ fiber y, ∀ σ : Gal(κ/F),
      repointedFieldPointGaloisHom E κ x y t (σ.restrictScalars E) =
        continuousConjAut (eqToIso (congrArg fiber hz))
          (fundamentalGroupHom r z (repointedFieldPointGaloisHom F κ w z s σ)) := by
  obtain ⟨tF, htF⟩ := exists_repointedFieldPointGaloisHom_pushforward
    F κ Ω r w (ξ E F ≫ x) hw z y hz s
  have h : ξ F κ ≫ ξ E F ≫ x = ξ E κ ≫ x :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (fieldGeometricPoint_comp E F κ))
  let a := eqToIso (congrArg fiber h)
  let t := a.symm ≪≫ tF
  refine ⟨t, fun σ => ?_⟩
  have hpath : a ≪≫ t = tF := by
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have ha := fieldSourceAbsoluteGaloisHom_eqToIso E F κ (ξ E F ≫ x) x h σ
  calc
    _ = t.conjAut (a.conjAut (fieldSourceAbsoluteGaloisHom F κ (ξ E F ≫ x) σ)) :=
      congrArg t.conjAut ha.symm
    _ = tF.conjAut (fieldSourceAbsoluteGaloisHom F κ (ξ E F ≫ x) σ) := by
      rw [← Iso.trans_conjAut, hpath]
    _ = _ := htF σ

end AlgebraicGeometry.FiniteEtale
