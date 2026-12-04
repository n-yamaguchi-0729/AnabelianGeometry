/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenPrimaryGalois
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.RelativeAbelJacobiTowerSquares

/-! # The boundary projections of the descended geometric open -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

variable {R E K : Type} [CommRing R] [Field E] [Field K]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  {C U : Scheme} (c : C ⟶ Spec (.of R))
  (i : U ⟶ Limits.pullback c (Spec.algebraMap R E))

local notation "bRE" => Spec.algebraMap R E
local notation "bEK" => Spec.algebraMap E K
local notation "bRK" => Spec.algebraMap R K
local notation "cE" => pullback.snd c bRE
local notation "cK" => pullback.snd c bRK
local notation "s" => i ≫ cE

/-- The compactification of the descended geometric open has the original
base map, curve projection, and open projection of the same marked fibre. -/
theorem descendedOpenEtaInclusion_boundaryProjections (h : bRK = bEK ≫ bRE) :
    let I := descendedOpenProperIso c bRE bRK h
    let e := I ≪≫ pullbackSymmetry bEK cE
    let j := descendedOpenEtaInclusion c bRE bRK h i
    e.hom ≫ pullback.snd cE bEK = cK ∧
      j ≫ e.hom ≫ pullback.fst cE bEK = pullback.snd bEK s ≫ i ∧
      j ≫ cK = pullback.fst bEK s := by
  intro I e j
  have hI : I.inv ≫ cK = pullback.fst bEK cE := by
    change (descendedOpenProperIso c bRE bRK h).inv ≫ cK = _
    rw [descendedOpenProperIso_inv_eq_tower c h, Category.assoc,
      relativeGroupBaseChangeTowerIso_snd, pullbackSymmetry_inv_comp_snd]
  have he : e.hom ≫ pullback.snd cE bEK = cK := by
    change (I.hom ≫ (pullbackSymmetry bEK cE).hom) ≫ pullback.snd cE bEK = cK
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd, ← hI, Iso.hom_inv_id_assoc]
  refine ⟨he, ?_, ?_⟩
  · change (coefficientModelMap bEK cE i ≫ I.inv) ≫
        (I.hom ≫ (pullbackSymmetry bEK cE).hom) ≫ pullback.fst cE bEK = _
    rw [Category.assoc I.hom, pullbackSymmetry_hom_comp_fst, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact pullback.lift_snd _ _ _
  · change (coefficientModelMap bEK cE i ≫ I.inv) ≫ cK = _
    rw [Category.assoc, hI]
    exact pullback.lift_fst _ _ _

end AnabelianGeometry.WeightFiltration
