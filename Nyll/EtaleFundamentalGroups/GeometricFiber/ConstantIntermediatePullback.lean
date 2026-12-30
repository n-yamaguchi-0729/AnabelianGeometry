/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantIntermediateInclusion
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback

/-! # Cartesian squares for nested constant field extensions -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  (E F : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
  (hEF : E ≤ F)

/-- The original nested constant-cover map is the actual base change of
the original inclusion of its two coefficient fields. -/
theorem constantIntermediatePullbackMap_isPullback
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    IsPullback (constantIntermediatePullbackMap k κ E F hEF f)
      (Limits.pullback.fst (originalConstantFieldCover k F).hom f)
      (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEF).toRingHom)) := by
  have hb : Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEF).toRingHom) ≫
      (originalConstantFieldCover k E).hom = (originalConstantFieldCover k F).hom := by
    change Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEF).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k E)) =
        Spec.map (CommRingCat.ofHom (algebraMap k F))
    rw [← Spec.map_comp]
    rfl
  apply IsPullback.flip
  refine IsPullback.of_bot ?_
    (constantIntermediatePullbackMap_fst k κ E F hEF f).symm
    (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom f)
  have hs : constantIntermediatePullbackMap k κ E F hEF f ≫
      Limits.pullback.snd (originalConstantFieldCover k E).hom f =
        Limits.pullback.snd (originalConstantFieldCover k F).hom f :=
    constantIntermediatePullbackMap_snd k κ E F hEF f
  exact (congrArg₂
    (fun (s : Limits.pullback (originalConstantFieldCover k F).hom f ⟶ X)
      (b : Spec (.of F) ⟶ Spec (.of k)) =>
        IsPullback (Limits.pullback.fst (originalConstantFieldCover k F).hom f) s b f)
    hs hb).mpr (IsPullback.of_hasPullback (originalConstantFieldCover k F).hom f)

/-- The actual open-pair square between nested constant covers is cartesian. -/
theorem constantIntermediatePullbackMap_open_isPullback
    {X U : Scheme.{u}} (c : X ⟶ Spec (.of k)) (j : U ⟶ X) :
    IsPullback (constantBaseChangeOpen k F c j)
      (constantIntermediatePullbackMap k κ E F hEF (j ≫ c))
      (constantIntermediatePullbackMap k κ E F hEF c)
      (constantBaseChangeOpen k E c j) := by
  refine IsPullback.of_bot ?_
    (constantIntermediatePullbackMap_open k κ E F hEF c j)
    (EtaleFundamentalGroups.coefficientBaseChange_isPullback
      (originalConstantFieldCover k E).hom c j)
  have hU : constantIntermediatePullbackMap k κ E F hEF (j ≫ c) ≫
      Limits.pullback.snd (originalConstantFieldCover k E).hom (j ≫ c) =
        Limits.pullback.snd (originalConstantFieldCover k F).hom (j ≫ c) :=
    constantIntermediatePullbackMap_snd k κ E F hEF (j ≫ c)
  have hC : constantIntermediatePullbackMap k κ E F hEF c ≫
      Limits.pullback.snd (originalConstantFieldCover k E).hom c =
        Limits.pullback.snd (originalConstantFieldCover k F).hom c :=
    constantIntermediatePullbackMap_snd k κ E F hEF c
  rw [hU, hC]
  exact EtaleFundamentalGroups.coefficientBaseChange_isPullback
    (originalConstantFieldCover k F).hom c j


end AlgebraicGeometry.FiniteEtale
