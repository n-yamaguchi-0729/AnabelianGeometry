module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationSquare
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ConstantFieldTower
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback

/-! # The actual constant tower respects the original open and compactification -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] (E : IntermediateField k κ)
    {C U : Scheme.{u}} (c : C ⟶ Spec (.of k)) (j : U ⟶ C)

local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k κ))
local notation "ψ" => Spec.map (CommRingCat.ofHom E.val.toRingHom)
local notation "cE" => Limits.pullback.fst a c
local notation "jE" => coefficientModelMap a c j
local notation "J" => coefficientModelMap b c j

/-- The actual constant-cover open is over the original coefficient projection. -/
theorem constantCoefficientModelMap_over_base :
    jE ≫ cE = Limits.pullback.fst a (j ≫ c) := Limits.pullback.lift_fst _ _ _

/-- The geometric open tower comparison retains the same original fields
and the actual coefficient-base-changed open. -/
def constantCoefficientOpenTowerIso :
    Limits.pullback ψ (jE ≫ cE) ≅ Limits.pullback b (j ≫ c) :=
  Limits.pullback.congrHom rfl (constantCoefficientModelMap_over_base k κ E c j) ≪≫
    constantFieldTowerIso k κ E U (j ≫ c)

/-- The actual iterated open and compactification maps form a commuting square. -/
theorem constantCoefficientOpenTowerIso_square :
    coefficientModelMap ψ cE jE ≫ (constantFieldTowerIso k κ E C c).hom =
      (constantCoefficientOpenTowerIso k κ E c j).hom ≫ J := by
  symm
  apply Limits.pullback.hom_ext
  · simp only [constantCoefficientOpenTowerIso, Iso.trans_hom, Category.assoc,
      coefficientModelMap, Limits.pullback.lift_fst, constantFieldTowerIso_hom_fst,
      Limits.pullback.congrHom_hom, Limits.pullback.lift_fst, Category.comp_id]
  · simp only [constantCoefficientOpenTowerIso, Iso.trans_hom, Category.assoc,
      coefficientModelMap, Limits.pullback.lift_snd, constantFieldTowerIso_hom_snd]
    rw [reassoc_of% (constantFieldTowerIso_hom_snd k κ E U (j ≫ c))]
    simp only [Limits.pullback.congrHom_hom, Limits.pullback.lift_snd_assoc, Category.id_comp,
      Category.assoc, Limits.pullback.lift_snd]

end AlgebraicGeometry.FiniteEtale
