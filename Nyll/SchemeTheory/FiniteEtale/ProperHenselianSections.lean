/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.RingTheory.Henselian

import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianPair
import StacksFrontier.RingTheory.Henselian.Pair.LocalRing

/-!
# Finite étale sections of a proper henselian family

The equivalence of finite étale covers across the closed fibre lifts a section
as a morphism from the identity cover.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- A section on the actual closed fibre of a finite étale cover of a proper
scheme over any henselian local ring extends to a section of the cover. -/
theorem exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (π : Y ⟶ X) [IsFinite π] [Etale π]
    (s₀ : pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ⟶ Y)
    (hs₀ : s₀ ≫ π = pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :
    ∃ s : X ⟶ Y, s ≫ π = 𝟙 X ∧
      pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ≫ s = s₀ := by
  let i := pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let F := finiteEtaleBaseChange i
  let : F.IsEquivalence := isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianPair
    R (IsLocalRing.maximalIdeal R) (henselianPair_maximalIdeal R) f
  let identityCover : FiniteEtaleOver X :=
    MorphismProperty.Over.mk ⊤ (𝟙 X) (finiteEtale.id_mem X)
  let cover : FiniteEtaleOver X := MorphismProperty.Over.mk ⊤ π ⟨inferInstance, inferInstance⟩
  let p := pullback.snd (𝟙 X) i
  let lift : pullback (𝟙 X) i ⟶ pullback π i :=
    pullback.lift (p ≫ s₀) p (by rw [Category.assoc, hs₀])
  let sectionOnFiber : F.obj identityCover ⟶ F.obj cover :=
    MorphismProperty.Over.homMk lift (pullback.lift_snd _ _ _) trivial
  obtain ⟨s, hs⟩ := F.map_surjective sectionOnFiber
  have hmap := finiteEtaleBaseChange_map_left_fst i s
  rw [show (finiteEtaleBaseChange i).map s = sectionOnFiber from hs] at hmap
  have hp : pullback.fst (𝟙 X) i = p ≫ i :=
    (Category.comp_id _).symm.trans pullback.condition
  refine ⟨s.left, MorphismProperty.Over.w s, (cancel_epi (pullback.snd (𝟙 X) i)).mp ?_⟩
  change p ≫ i ≫ s.left = p ≫ s₀
  erw [← Category.assoc, ← hp]
  have eq : pullback.fst (𝟙 X) i ≫ s.left = lift ≫ pullback.fst π i := hmap.symm
  erw [eq]
  exact pullback.lift_fst _ _ _

end AlgebraicGeometry
