/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.RelativeAbelJacobiTowerSquares
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedTateActionOnCoefficientMorphism

/-! # The Abel–Jacobi map of the original descended geometric open -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open AnabelianGeometry.WeightFiltration EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

variable {R E K : Type} [CommRing R] [Field E] [Field K]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  {C J U : Scheme} (c : C ⟶ Spec (.of R)) (j : J ⟶ Spec (.of R))
  (a : C ⟶ J) (ha : a ≫ j = c)
  (i : U ⟶ Limits.pullback c (Spec.algebraMap R E))

local notation "bRE" => Spec.algebraMap R E
local notation "bEK" => Spec.algebraMap E K
local notation "bRK" => Spec.algebraMap R K
local notation "cE" => pullback.snd c bRE
local notation "jE" => pullback.snd j bRE
local notation "aE" => properFamilyFiberMap c j a ha bRE
local notation "aK" => properFamilyFiberMap c j a ha bRK
local notation "eJ" => relativeGroupBaseChangeTowerIso (F := E) (K := K) (j := j)

/-- The Abel–Jacobi comparison built over the coefficient field is the
restriction of the literal generic Abel–Jacobi map of the original family. -/
theorem coefficientModelMapOver_comp_descendedOpenAbelJacobi
    (h : bRK = bEK ≫ bRE) :
    let hf : (i ≫ aE) ≫ jE = i ≫ cE :=
      (Category.assoc _ _ _).trans (congrArg (i ≫ ·) (properFamilyFiberMap_snd c j a ha bRE))
    coefficientModelMapOver (K := K) (i ≫ cE) (i ≫ aE) hf ≫
        (pullbackSymmetry jE bEK).inv ≫ (Iso.hom eJ) =
      (coefficientModelMap bEK cE i ≫ (descendedOpenProperIso c bRE bRK h).inv) ≫ aK := by
  intro hf
  let q := coefficientModelMapOver (K := K) (i ≫ cE) (i ≫ aE) hf
  let m := coefficientModelMap bEK cE i
  let u := (pullbackSymmetry jE bEK).inv
  let v := (descendedOpenProperIso c bRE bRK h).inv
  let eC := relativeGroupBaseChangeTowerIso (F := E) (K := K) (j := c)
  let uC := (pullbackSymmetry cE bEK).inv
  have hv : v = uC ≫ eC.hom := descendedOpenProperIso_inv_eq_tower c h
  have hv₁ : v ≫ pullback.fst c bRK = pullback.snd bEK cE ≫ pullback.fst c bRE := by
    rw [hv, Category.assoc, relativeGroupBaseChangeTowerIso_fst, ← Category.assoc uC,
      pullbackSymmetry_inv_comp_fst]
  have hv₂ : v ≫ pullback.snd c bRK = pullback.fst bEK cE := by
    rw [hv, Category.assoc, relativeGroupBaseChangeTowerIso_snd, pullbackSymmetry_inv_comp_snd]
  have hq₁ : q ≫ pullback.snd bEK jE = pullback.snd bEK (i ≫ cE) ≫ i ≫ aE :=
    pullback.lift_snd _ _ _
  have hq₂ : q ≫ pullback.fst bEK jE = pullback.fst bEK (i ≫ cE) :=
    pullback.lift_fst _ _ _
  have hm₁ : m ≫ pullback.snd bEK cE = pullback.snd bEK (i ≫ cE) ≫ i :=
    pullback.lift_snd _ _ _
  have hm₂ : m ≫ pullback.fst bEK cE = pullback.fst bEK (i ≫ cE) :=
    pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · change (q ≫ u ≫ (Iso.hom eJ)) ≫ pullback.fst j bRK = ((m ≫ v) ≫ aK) ≫ pullback.fst j bRK
    calc
      _ = (q ≫ pullback.snd bEK jE) ≫ pullback.fst j bRE := by
        rw [Category.assoc q, Category.assoc u, relativeGroupBaseChangeTowerIso_fst,
          ← Category.assoc u, pullbackSymmetry_inv_comp_fst, ← Category.assoc q]
      _ = (m ≫ pullback.snd bEK cE) ≫ pullback.fst c bRE ≫ a := by
        rw [hq₁, Category.assoc, Category.assoc i, properFamilyFiberMap_fst, hm₁, Category.assoc]
      _ = _ := by
        rw [Category.assoc (m ≫ v), properFamilyFiberMap_fst, Category.assoc m v,
          ← Category.assoc v, hv₁, ← Category.assoc m]
        exact (Category.assoc _ _ _).symm
  · change (q ≫ u ≫ (Iso.hom eJ)) ≫ pullback.snd j bRK = ((m ≫ v) ≫ aK) ≫ pullback.snd j bRK
    rw [Category.assoc q, Category.assoc u, relativeGroupBaseChangeTowerIso_snd,
      pullbackSymmetry_inv_comp_snd, hq₂, Category.assoc (m ≫ v), properFamilyFiberMap_snd,
      Category.assoc m, hv₂, hm₂]

end AlgebraicGeometry.FiniteEtale
