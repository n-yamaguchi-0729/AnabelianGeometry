/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible

/-! # Pullback of normalized rigidified line bundles -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

variable {R : Type u} [CommRing R] {C S T U : Scheme.{u}}
  {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 _) c}
  {s : S ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)} {u₀ : U ⟶ Spec (.of R)}

theorem alongNormalized (M : RigidifiedLineBundle c ε s) (a : SchemeHomOver t s)
    (b : SchemeHomOver u₀ t) {L : (pullback c t).Modules} (inv : Scheme.Modules.IsInvertible L)
    (i : (M.pullbackAlong a).L ≅ Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t) L) :
    Nonempty ((M.pullbackAlong (postComp a b)).L ≅
      Scheme.Modules.rigidify (rigSection c u₀ ε) (pullback.snd c u₀)
        ((Scheme.Modules.pullback (baseChangeSnd c b)).obj L)) :=
  ⟨(M.pullbackAlongPullbackAlongIso a b).symm ≪≫
    (Scheme.Modules.pullback (baseChangeSnd c b)).mapIso i ≪≫
    (nonempty_ofInvertible_pullbackAlong_iso (ε := ε) b inv).some⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
