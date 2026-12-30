/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PrimePowerMultiplicationTower
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenPrimaryGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecializationFunctor

/-! # The original Abel–Jacobi morphism along a two-step coefficient extension -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian.RelativeGroupLaw AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

universe u

section Tower

variable {R E K : Type u} [CommRing R] [Field E] [Field K]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  {C J : Scheme.{u}} (c : C ⟶ Spec (.of R)) (j : J ⟶ Spec (.of R))
  (a : C ⟶ J) (ha : a ≫ j = c)

local notation "bRE" => Spec.algebraMap R E
local notation "bEK" => Spec.algebraMap E K
local notation "bRK" => Spec.algebraMap R K
local notation "cE" => pullback.snd c bRE
local notation "jE" => pullback.snd j bRE
local notation "aE" => properFamilyFiberMap c j a ha bRE
local notation "aK" => properFamilyFiberMap c j a ha bRK
local notation "eC" => relativeGroupBaseChangeTowerIso (F := E) (K := K) (j := c)
local notation "eJ" => relativeGroupBaseChangeTowerIso (F := E) (K := K) (j := j)

/-- The two successive fibre maps and the direct map agree on the actual
pullbacks of a relative Abel–Jacobi morphism. -/
theorem properFamilyFiberMap_tower :
    let hE : aE ≫ jE = cE := properFamilyFiberMap_snd c j a ha bRE
    properFamilyFiberMap cE jE aE hE bEK ≫ (eJ).hom = (eC).hom ≫ aK := by
  intro hE
  let aEK := properFamilyFiberMap cE jE aE hE bEK
  have hC : (eC).hom ≫ pullback.fst c bRK =
      pullback.fst cE bEK ≫ pullback.fst c bRE :=
    relativeGroupBaseChangeTowerIso_fst
  have hJ : (eJ).hom ≫ pullback.fst j bRK =
      pullback.fst jE bEK ≫ pullback.fst j bRE :=
    relativeGroupBaseChangeTowerIso_fst
  apply pullback.hom_ext
  · calc
      (aEK ≫ (eJ).hom) ≫ pullback.fst j bRK =
          (aEK ≫ pullback.fst jE bEK) ≫ pullback.fst j bRE := by
            rw [Category.assoc, hJ, ← Category.assoc]
      _ = pullback.fst cE bEK ≫ (aE ≫ pullback.fst j bRE) := by
        rw [properFamilyFiberMap_fst, Category.assoc]
      _ = (pullback.fst cE bEK ≫ pullback.fst c bRE) ≫ a := by
        rw [properFamilyFiberMap_fst, ← Category.assoc]
      _ = ((eC).hom ≫ pullback.fst c bRK) ≫ a := by rw [hC]
      _ = ((eC).hom ≫ aK) ≫ pullback.fst j bRK :=
        (Category.assoc _ _ _).trans ((congrArg ((eC).hom ≫ ·)
          (properFamilyFiberMap_fst c j a ha bRK).symm).trans (Category.assoc _ _ _).symm)
  · calc
      (aEK ≫ (eJ).hom) ≫ pullback.snd j bRK =
          aEK ≫ pullback.snd jE bEK := by
            rw [Category.assoc, relativeGroupBaseChangeTowerIso_snd]
      _ = pullback.snd cE bEK := properFamilyFiberMap_snd cE jE aE hE bEK
      _ = ((eC).hom ≫ aK) ≫ pullback.snd j bRK := by
        rw [Category.assoc, properFamilyFiberMap_snd, relativeGroupBaseChangeTowerIso_snd]

end Tower

section DescendedComparison

variable {R E K : Type} [CommRing R] [Field E] [Field K]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  {C J : Scheme} (c : C ⟶ Spec (.of R)) (j : J ⟶ Spec (.of R))
  (a : C ⟶ J) (ha : a ≫ j = c)

local notation "bRE" => Spec.algebraMap R E
local notation "bEK" => Spec.algebraMap E K
local notation "bRK" => Spec.algebraMap R K
local notation "cE" => pullback.snd c bRE
local notation "jE" => pullback.snd j bRE
local notation "aE" => properFamilyFiberMap c j a ha bRE
local notation "aK" => properFamilyFiberMap c j a ha bRK
local notation "eC" => relativeGroupBaseChangeTowerIso (F := E) (K := K) (j := c)
local notation "eJ" => relativeGroupBaseChangeTowerIso (F := E) (K := K) (j := j)

/-- The comparison in descended specialization is the same actual tower
pullback comparison, after switching the order of the pullback factors. -/
theorem descendedOpenProperIso_inv_eq_tower
    (h : bRK = bEK ≫ bRE) :
    (descendedOpenProperIso c bRE bRK h).inv =
      (pullbackSymmetry cE bEK).inv ≫ (eC).hom := by
  let I := descendedOpenProperIso c bRE bRK h
  let H := (fieldBaseChangeMap_isPullback c bRE bRK (algebraMap E K) h).flip
  let e := (eC).hom
  let σ := pullbackSymmetry cE bEK
  have hp : I.hom ≫ pullback.snd bEK cE =
      fieldBaseChangeMap c bRE bRK (algebraMap E K) h := H.isoPullback_hom_snd
  have hf : I.hom ≫ pullback.fst bEK cE = pullback.snd c bRK := H.isoPullback_hom_fst
  have hp' : I.inv ≫ fieldBaseChangeMap c bRE bRK (algebraMap E K) h =
      pullback.snd bEK cE := by rw [← hp, ← Category.assoc, I.inv_hom_id, Category.id_comp]
  have hf' : I.inv ≫ pullback.snd c bRK = pullback.fst bEK cE := by
    rw [← hf, ← Category.assoc, I.inv_hom_id, Category.id_comp]
  have heF : e ≫ pullback.fst c bRK = pullback.fst cE bEK ≫ pullback.fst c bRE :=
    relativeGroupBaseChangeTowerIso_fst
  have heS : e ≫ pullback.snd c bRK = pullback.snd cE bEK :=
    relativeGroupBaseChangeTowerIso_snd
  have hsF : σ.inv ≫ pullback.fst cE bEK = pullback.snd bEK cE :=
    pullbackSymmetry_inv_comp_fst cE bEK
  have hsS : σ.inv ≫ pullback.snd cE bEK = pullback.fst bEK cE :=
    pullbackSymmetry_inv_comp_snd cE bEK
  apply pullback.hom_ext
  · change I.inv ≫ pullback.fst c bRK = (σ.inv ≫ e) ≫ pullback.fst c bRK
    calc
      _ = I.inv ≫ (fieldBaseChangeMap c bRE bRK (algebraMap E K) h ≫
          pullback.fst c bRE) := congrArg (I.inv ≫ ·)
        (fieldBaseChangeMap_fst c bRE bRK (algebraMap E K) h).symm
      _ = pullback.snd bEK cE ≫ pullback.fst c bRE :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst c bRE) hp')
      _ = σ.inv ≫ (pullback.fst cE bEK ≫ pullback.fst c bRE) :=
        (congrArg (· ≫ pullback.fst c bRE) hsF.symm).trans (Category.assoc _ _ _)
      _ = _ := (congrArg (σ.inv ≫ ·) heF.symm).trans (Category.assoc _ _ _).symm
  · change I.inv ≫ pullback.snd c bRK = (σ.inv ≫ e) ≫ pullback.snd c bRK
    exact hf'.trans (hsS.symm.trans ((congrArg (σ.inv ≫ ·) heS.symm).trans
      (Category.assoc _ _ _).symm))

end DescendedComparison

section OpenSquare

variable {U C₀ J₀ B B' : Scheme} (c₀ : C₀ ⟶ B) (j₀ : J₀ ⟶ B)
  (a₀ : C₀ ⟶ J₀) (ha₀ : a₀ ≫ j₀ = c₀) (i₀ : U ⟶ C₀) (b₀ : B' ⟶ B)

/-- Composition with the actual open inclusion commutes with coefficient
base change, including the switch between the two pullback conventions. -/
theorem properFamilyFiberMap_comp_coefficientModelMap :
    let h : (i₀ ≫ a₀) ≫ j₀ = i₀ ≫ c₀ :=
      (Category.assoc _ _ _).trans (congrArg (i₀ ≫ ·) ha₀)
    (pullbackSymmetry (i₀ ≫ c₀) b₀).inv ≫
        properFamilyFiberMap (i₀ ≫ c₀) j₀ (i₀ ≫ a₀) h b₀ =
      (coefficientModelMap b₀ c₀ i₀ ≫ (pullbackSymmetry c₀ b₀).inv) ≫
        properFamilyFiberMap c₀ j₀ a₀ ha₀ b₀ := by
  intro h
  let g := coefficientModelMap b₀ c₀ i₀
  let f := (pullbackSymmetry c₀ b₀).inv
  let s := (pullbackSymmetry (i₀ ≫ c₀) b₀).inv
  let p := pullback.snd b₀ (i₀ ≫ c₀)
  let t := properFamilyFiberMap (i₀ ≫ c₀) j₀ (i₀ ≫ a₀) h b₀
  let q := properFamilyFiberMap c₀ j₀ a₀ ha₀ b₀
  have hs : s ≫ pullback.fst (i₀ ≫ c₀) b₀ = p := pullbackSymmetry_inv_comp_fst _ _
  have hf : f ≫ pullback.fst c₀ b₀ = pullback.snd b₀ c₀ := pullbackSymmetry_inv_comp_fst _ _
  have hg₁ : g ≫ pullback.snd b₀ c₀ = p ≫ i₀ := pullback.lift_snd _ _ _
  have hg₂ : g ≫ pullback.fst b₀ c₀ = pullback.fst b₀ (i₀ ≫ c₀) := pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · change (s ≫ t) ≫ pullback.fst j₀ b₀ = ((g ≫ f) ≫ q) ≫ pullback.fst j₀ b₀
    calc
      _ = p ≫ i₀ ≫ a₀ := by
        rw [Category.assoc, properFamilyFiberMap_fst, ← Category.assoc s, hs]
      _ = (g ≫ pullback.snd b₀ c₀) ≫ a₀ := by rw [hg₁, Category.assoc]
      _ = (g ≫ f) ≫ pullback.fst c₀ b₀ ≫ a₀ := by
        rw [hf.symm]
        simp only [Category.assoc]
      _ = _ := by rw [Category.assoc (g ≫ f), properFamilyFiberMap_fst]
  · change (s ≫ t) ≫ pullback.snd j₀ b₀ = ((g ≫ f) ≫ q) ≫ pullback.snd j₀ b₀
    have h₂ : f ≫ pullback.snd c₀ b₀ = pullback.fst b₀ c₀ := pullbackSymmetry_inv_comp_snd _ _
    rw [Category.assoc, properFamilyFiberMap_snd, pullbackSymmetry_inv_comp_snd,
      Category.assoc, properFamilyFiberMap_snd, Category.assoc, h₂, hg₂]

end OpenSquare

end AlgebraicGeometry.FiniteEtale
