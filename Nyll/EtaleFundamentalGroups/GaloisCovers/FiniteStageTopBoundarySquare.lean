module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteStageCoverCompactification
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiniteStageGeometricCover

/-! # The original compactification square after geometric base change -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups

private theorem range_of_coefficientPullback
    {S' S A B : Scheme} (b : S' ⟶ S) (f : B ⟶ S) (a : A ⟶ B) :
    Set.range (coefficientModelMap b f a) =
      (pullback.snd b f) ⁻¹' Set.range a := by
  let h := coefficientBaseChange_isPullback b f a
  have ha : h.isoPullback.hom ≫ pullback.fst (pullback.snd b f) a =
      coefficientModelMap b f a := h.isoPullback_hom_fst
  rw [← ha]
  change Set.range (pullback.fst (pullback.snd b f) a ∘ h.isoPullback.hom) = _
  have hs : Function.Surjective h.isoPullback.hom := h.isoPullback.hom.homeomorph.surjective
  rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ, Scheme.Pullback.range_fst]

section

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ] (E : IntermediateField k κ)
  {C X : Scheme} (c : C ⟶ Spec (.of k)) (j : X ⟶ C)
  (W : FiniteEtale (pullback (Spec.algebraMap k E) (j ≫ c)))
  {N : Scheme} (n : N ⟶ Spec (.of E)) (i : W.left ⟶ N)
  (d : N ⟶ pullback (Spec.algebraMap k E) c)

local notation "bE" => Spec.algebraMap k E
local notation "bκ" => Spec.algebraMap k κ
local notation "ψ" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (IntermediateField.val E)))
local notation "f" => j ≫ c
local notation "w" => W.hom ≫ pullback.fst bE (j ≫ c)
local notation "cE" => pullback.fst bE c
local notation "jE" => coefficientModelMap bE c j
local notation "jκ" => coefficientModelMap bκ c j
local notation "p" => finiteStageGeometricCoverMap k κ E (j ≫ c) W

/-- The compactification of the actual finite coefficient cover pulls back
to a finite proper extension of the actual geometric top cover. -/
theorem exists_finiteStageTopBoundarySquare [IsOpenImmersion i] [IsFinite d]
    (hn : n = d ≫ cE) (hi : i ≫ n = w) (hsq : i ≫ d = W.hom ≫ jE)
    (hboundary : ∀ z : N, z ∉ Set.range i ↔ d z ∉ Set.range jE) :
    ∃ (iκ : pullback ψ w ⟶ pullback ψ n) (dκ : pullback ψ n ⟶ pullback bκ c),
      IsOpenImmersion iκ ∧ IsFinite dκ ∧
      iκ ≫ pullback.fst ψ n = pullback.fst ψ w ∧
      iκ ≫ pullback.snd ψ n = pullback.snd ψ w ≫ i ∧
      dκ ≫ pullback.fst bκ c = pullback.fst ψ n ∧
      iκ ≫ dκ = p ≫ jκ ∧
      ∀ z : (pullback ψ n : Scheme), z ∉ Set.range iκ ↔ dκ z ∉ Set.range jκ := by
  let ei : pullback ψ w ≅ pullback ψ (i ≫ n) := pullback.congrHom rfl hi.symm
  let ed : pullback ψ n ≅ pullback ψ (d ≫ cE) := pullback.congrHom rfl hn
  let ie := coefficientModelMap ψ n i
  let de := coefficientModelMap ψ cE d
  let tower := constantFieldTowerIso k κ E C c
  let iκ := ei.hom ≫ ie
  let dκ := ed.hom ≫ de ≫ tower.hom
  let : IsOpenImmersion ie := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback ψ n i).flip inferInstance
  let : IsFinite de := MorphismProperty.of_isPullback (P := @IsFinite)
    (coefficientBaseChange_isPullback ψ cE d).flip inferInstance
  have hie_fst : iκ ≫ pullback.fst ψ n = pullback.fst ψ w := by
    simp only [iκ, ie, coefficientModelMap, ei, pullback.congrHom_hom, Category.assoc,
      pullback.lift_fst, Category.comp_id]
  have hie_snd : iκ ≫ pullback.snd ψ n = pullback.snd ψ w ≫ i := by
    simp only [iκ, ie, coefficientModelMap, ei, pullback.congrHom_hom, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]
  have hde_fst : dκ ≫ pullback.fst bκ c = pullback.fst ψ n := by
    simp only [dκ, de, coefficientModelMap, tower, ed, pullback.congrHom_hom, Category.assoc,
      constantFieldTowerIso_hom_fst, pullback.lift_fst, Category.comp_id]
  have hde_snd : dκ ≫ pullback.snd bκ c = pullback.snd ψ n ≫ d ≫ pullback.snd bE c := by
    simp only [dκ, de, coefficientModelMap, tower, ed, pullback.congrHom_hom, pullback.map,
      Category.assoc, constantFieldTowerIso_hom_snd, pullback.lift_snd_assoc, Category.comp_id]
  have hpcoeff : p ≫ pullback.fst bκ (j ≫ c) = pullback.fst ψ w := by
    rw [finiteStageGeometricCoverMap, Category.assoc, constantFieldTowerIso_hom_fst]
    exact pullback.lift_fst _ _ _
  have hsqκ : iκ ≫ dκ = p ≫ jκ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hde_fst, hie_fst, Category.assoc]
      rw [show jκ ≫ pullback.fst bκ c = pullback.fst bκ (j ≫ c) from
        pullback.lift_fst _ _ _]
      exact hpcoeff.symm
    · rw [Category.assoc, hde_snd, ← Category.assoc iκ, hie_snd]
      rw [Category.assoc, ← Category.assoc i, hsq]
      rw [Category.assoc, Category.assoc]
      rw [show jE ≫ pullback.snd bE c = pullback.snd bE (j ≫ c) ≫ j from
        pullback.lift_snd _ _ _]
      rw [show jκ ≫ pullback.snd bκ c = pullback.snd bκ (j ≫ c) ≫ j from
        pullback.lift_snd _ _ _]
      rw [← Category.assoc p, finiteStageGeometricCoverMap_comp, Category.assoc,
        Category.assoc]
  refine ⟨iκ, dκ, ?_, ?_, hie_fst, hie_snd, hde_fst, hsqκ, ?_⟩
  · dsimp only [iκ]
    infer_instance
  · dsimp only [dκ]
    infer_instance
  intro z
  have hrange : Set.range iκ = (pullback.snd ψ n) ⁻¹' Set.range i :=
    (ei.hom.surjective.range_comp ie).trans (range_of_coefficientPullback ψ n i)
  have hjE : Set.range jE = (pullback.snd bE c) ⁻¹' Set.range j :=
    range_of_coefficientPullback bE c j
  have hjκ : Set.range jκ = (pullback.snd bκ c) ⁻¹' Set.range j :=
    range_of_coefficientPullback bκ c j
  rw [hrange, hjκ]
  have hz := hboundary (pullback.snd ψ n z)
  rw [hjE] at hz
  change pullback.snd ψ n z ∉ Set.range i ↔ (dκ ≫ pullback.snd bκ c) z ∉ Set.range j
  rw [hde_snd]
  exact hz

end

end EtaleFundamentalGroups
