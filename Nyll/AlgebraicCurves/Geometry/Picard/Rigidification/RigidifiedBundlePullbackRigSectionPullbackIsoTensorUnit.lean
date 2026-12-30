/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Invertible.Field

import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-!
Triviality along a rigidifying section after pulling back a rigidified line bundle from a field.
-/

@[expose] public section

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open CategoryTheory CategoryTheory.Limits MonoidalCategory NeronModelInfra

universe u

theorem nonempty_pullback_rigSection_pullbackAlong_iso_tensorUnit
    {k : Type u} [Field k] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c}
    (N : RigidifiedLineBundle c ε (𝟙 (Spec (CommRingCat.of k))))
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    Nonempty ((Scheme.Modules.pullback (rigSection c t P)).obj (N.pullbackAlong ⟨t,
      Category.comp_id t⟩).L ≅
      𝟙_ T.Modules) := by
  let ψ : SchemeHomOver t (𝟙 (Spec (CommRingCat.of k))) := ⟨t, Category.comp_id t⟩
  let σ := rigSection c (𝟙 (Spec (CommRingCat.of k))) P
  exact (Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field k
    ((Scheme.Modules.pullback σ).obj N.L) (N.isInvertible.pullback σ)).map fun e =>
      Stacks.Cech.pullbackSquareIso σ (baseChangeSnd c ψ) t (rigSection c t P)
        (rigSection_baseChangeSnd c P ψ) N.L ≪≫
      (Scheme.Modules.pullback t).mapIso e ≪≫ Scheme.Modules.pullbackTensorUnitObjIso t


end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
