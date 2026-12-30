/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.RelativeAbelJacobiTowerSquares
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenBoundaryProjections

/-! # The geometric fibre of the descended open -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
  EtaleFundamentalGroups
open GoodReductionJacobian.RelativeGroupLaw

namespace AnabelianGeometry.WeightFiltration

variable {R E K : Type} [CommRing R] [Field E] [Field K]
  [Algebra R E] [Algebra R K] [Algebra E K] [IsScalarTower R E K]
  {C : Scheme} (c : C ⟶ Spec (.of R)) (O : C.Opens)

local notation "bRE" => Spec.algebraMap R E
local notation "bEK" => Spec.algebraMap E K
local notation "bRK" => Spec.algebraMap R K
local notation "f" => O.ι ≫ c
local notation "cE" => pullback.snd c bRE

/-- The two ways of forming the descended geometric open preserve the
original maps to the relative open and to its geometric compactification. -/
theorem exists_descendedOpenGeometricIso_over_original
    (h : bRK = bEK ≫ bRE) :
    let U := pullback f bRE
    let i : U ⟶ pullback c bRE :=
      (pullbackSymmetry f bRE).hom ≫ coefficientModelMap bRE c O.ι ≫
        (pullbackSymmetry bRE c).hom
    let W := pullback bEK (i ≫ cE)
    ∃ J : W ≅ pullback bRK f,
      J.hom ≫ pullback.snd bRK f = pullback.snd bEK (i ≫ cE) ≫ pullback.fst f bRE ∧
      J.hom ≫ pullback.fst bRK f = pullback.fst bEK (i ≫ cE) ∧
      (pullback.snd bEK (i ≫ cE) ≫ pullback.fst f bRE) ≫ O.ι =
        descendedOpenEtaInclusion c bRE bRK h i ≫ pullback.fst c bRK := by
  intro U i W
  have hi₁ : i ≫ cE = pullback.snd f bRE := by
    change ((pullbackSymmetry f bRE).hom ≫ coefficientModelMap bRE c O.ι ≫
      (pullbackSymmetry bRE c).hom) ≫ cE = _
    simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst,
      pullbackSymmetry_hom_comp_fst]
  have hi₂ : i ≫ pullback.fst c bRE = pullback.fst f bRE ≫ O.ι := by
    change ((pullbackSymmetry f bRE).hom ≫ coefficientModelMap bRE c O.ι ≫
      (pullbackSymmetry bRE c).hom) ≫ pullback.fst c bRE = _
    simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd,
      pullbackSymmetry_hom_comp_snd_assoc]
  let a := pullback.snd bEK (i ≫ cE) ≫ pullback.fst f bRE
  have hL : IsPullback (pullback.snd bEK (i ≫ cE)) (pullback.fst bEK (i ≫ cE))
      (pullback.snd f bRE) bEK := by
    have hL₀ := (IsPullback.of_hasPullback bEK (i ≫ cE)).flip
    exact hi₁ ▸ hL₀
  have hW : IsPullback (pullback.fst bEK (i ≫ cE)) a bRK f := by
    rw [h]
    exact (hL.paste_horiz (IsPullback.of_hasPullback f bRE)).flip
  let J := hW.isoPullback
  have h₁ : J.hom ≫ pullback.snd bRK f = a := hW.isoPullback_hom_snd
  have h₂ : J.hom ≫ pullback.fst bRK f = pullback.fst bEK (i ≫ cE) := hW.isoPullback_hom_fst
  refine ⟨J, h₁, h₂, ?_⟩
  have hC : (descendedOpenProperIso c bRE bRK h).inv ≫ pullback.fst c bRK =
      pullback.snd bEK cE ≫ pullback.fst c bRE := by
    rw [descendedOpenProperIso_inv_eq_tower c h, Category.assoc,
      relativeGroupBaseChangeTowerIso_fst, pullbackSymmetry_inv_comp_fst_assoc]
  calc
    _ = pullback.snd bEK (i ≫ cE) ≫ (pullback.fst f bRE ≫ O.ι) :=
      Category.assoc _ _ _
    _ = pullback.snd bEK (i ≫ cE) ≫ (i ≫ pullback.fst c bRE) :=
      congrArg (pullback.snd bEK (i ≫ cE) ≫ ·) hi₂.symm
    _ = _ := by
      change _ = (coefficientModelMap bEK cE i ≫ (descendedOpenProperIso c bRE bRK h).inv) ≫
        pullback.fst c bRK
      simp only [Category.assoc, hC, pullback.lift_snd_assoc]

end AnabelianGeometry.WeightFiltration
