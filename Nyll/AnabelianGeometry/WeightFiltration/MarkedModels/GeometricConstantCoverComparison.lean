module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.RationalModels.AlignedRationalModelAmbient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-! # Comparing the original and finite-model geometric base changes -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace

namespace AnabelianGeometry.WeightFiltration

universe u

variable (k E κ : Type u) [Field k] [Field E] [Field κ]
  [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The actual iterated and direct geometric base changes over the same closure. -/
def geometricConstantCoverIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) ≅
    pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f :=
  coefficientTowerPullbackIso
    (Spec.map (CommRingCat.ofHom (algebraMap k E)))
    (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
    (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
    (configurationCoefficientTower_comp k E κ) f _ rfl

/-- The coefficient projection of the tower isomorphism is the original projection. -/
theorem geometricConstantCoverIso_comp_coefficient :
    (geometricConstantCoverIso k E κ f).hom ≫ pullback.fst _ f = pullback.fst _ _ :=
  coefficientTowerPullbackIso_hom_fst _ _ _ _ _ _ _

/-- The curve projection of the tower isomorphism is the composite of the original
geometric-to-constant and constant-to-arithmetic morphisms. -/
theorem geometricConstantCoverIso_comp_curve :
    (geometricConstantCoverIso k E κ f).hom ≫ pullback.snd _ f =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k E))) f :=
  coefficientTowerPullbackIso_hom_snd _ _ _ _ _ _ _

private theorem pointedFundamentalGroupHom_apply_congr
    {Y Z : Scheme.{u}} {Ω : Type u} [Field Ω]
    (r s : Y ⟶ Z) (h : r = s) (x : Spec (.of Ω) ⟶ Y) (z : Spec (.of Ω) ⟶ Z)
    (hr : x ≫ r = z) (hs : x ≫ s = z) (a : π₁ᵉᵗ(x)) :
    pointedFundamentalGroupHom r x z hr a = pointedFundamentalGroupHom s x z hs a := by
  subst s
  rfl

/-- At matched generic points the pointed maps from the geometric tower to the
original curve give the same element of its actual étale fundamental group. -/
theorem geometricConstantCoverIso_pointed_projection
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f))
    (y : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)
    (xE : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f)
    (xk : Spec (.of Ω) ⟶ X)
    (hxy : x ≫ (geometricConstantCoverIso k E κ f).hom = y)
    (hxE : x ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) = xE)
    (hEk : xE ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k E))) f = xk)
    (hyk : y ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f = xk)
    (a : π₁ᵉᵗ(x)) :
    pointedFundamentalGroupHom (pullback.snd _ f) y xk hyk
        (pointedFundamentalGroupHom (geometricConstantCoverIso k E κ f).hom x y hxy a) =
      pointedFundamentalGroupHom (pullback.snd _ f) xE xk hEk
        (pointedFundamentalGroupHom (pullback.snd _ _) x xE hxE a) := by
  have hcomp₁ := DFunLike.congr_fun (pointedFundamentalGroupHom_comp
    (geometricConstantCoverIso k E κ f).hom (pullback.snd _ f) x y xk hxy hyk) a
  have hcomp₂ := DFunLike.congr_fun (pointedFundamentalGroupHom_comp
    (pullback.snd _ _) (pullback.snd _ f) x xE xk hxE hEk) a
  have hhom := geometricConstantCoverIso_comp_curve k E κ f
  exact hcomp₁.trans ((pointedFundamentalGroupHom_apply_congr _ _ hhom x xk _ _ a).trans
    hcomp₂.symm)

end AnabelianGeometry.WeightFiltration
