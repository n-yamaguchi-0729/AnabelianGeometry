/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.GenericFieldSource
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality

/-! # Naturality of the actual generic-field source identification -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace EtaleFundamentalGroups

universe u

/-- Identifying an actual generic field source with the function field of
its target respects the actual extension map from the base. -/
theorem genericFieldSourceRingEquiv_comp_functionFieldMap
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (hf : DenseRange f)
    {L : Type u} [Field L] [Algebra X.functionField L]
    (p : Spec (.of L) ⟶ Y) [IsDominant p] [IsPreimmersion p]
    (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
      X.fromSpecStalk (genericPoint X)) :
    (genericFieldSourceRingEquiv p).toRingHom.comp (f.denseFieldMap hf) =
      algebraMap X.functionField L := by
  have hr : Spec.map (CommRingCat.ofHom (genericFieldSourceRingEquiv p).toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) = p :=
    genericFieldSourceIso_hom_fromSpecStalk p
  have hcat : CommRingCat.ofHom
      ((genericFieldSourceRingEquiv p).toRingHom.comp (f.denseFieldMap hf)) =
      CommRingCat.ofHom (algebraMap X.functionField L) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    rw [show CommRingCat.ofHom
        ((genericFieldSourceRingEquiv p).toRingHom.comp (f.denseFieldMap hf)) =
        CommRingCat.ofHom (f.denseFieldMap hf) ≫
          CommRingCat.ofHom (genericFieldSourceRingEquiv p).toRingHom from rfl,
      Spec.map_comp, Category.assoc, Spec_functionFieldMap_fromSpecStalk f hf,
      ← Category.assoc, hr, hp]
  exact congrArg CommRingCat.Hom.hom hcat

/-- An actual root in the generic source field becomes an actual root in
the covering scheme's function field under this proved comparison. -/
theorem genericFieldSourceRingEquiv_symm_pow
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (hf : DenseRange f)
    {L : Type u} [Field L] [Algebra X.functionField L]
    (p : Spec (.of L) ⟶ Y) [IsDominant p] [IsPreimmersion p]
    (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
      X.fromSpecStalk (genericPoint X))
    (a : X.functionField) (b : L) (n : ℕ)
    (hb : b ^ n = algebraMap X.functionField L a) :
    ((genericFieldSourceRingEquiv p).symm b) ^ n = f.denseFieldMap hf a := by
  apply (genericFieldSourceRingEquiv p).injective
  rw [map_pow, RingEquiv.apply_symm_apply, hb]
  exact (DFunLike.congr_fun
    (genericFieldSourceRingEquiv_comp_functionFieldMap f hf p hp) a).symm

end EtaleFundamentalGroups
