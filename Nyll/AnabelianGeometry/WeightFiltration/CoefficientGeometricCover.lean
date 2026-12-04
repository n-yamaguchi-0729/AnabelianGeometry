/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CoverCoefficientSourceLift

/-! # The geometric cover at the same arithmetic fibre point -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

section

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (V : FiniteEtale X)

local notation "c" => Spec.algebraMap k κ
local notation "Y" => (pullback c f : Scheme)
local notation "u" => pullback.snd c f
local notation "v" => pullback.snd c (V.hom ≫ f)

/-- Scalar extension of the original finite étale cover, in the
coefficient chart on which the coefficient automorphisms are defined. -/
noncomputable def coefficientGeometricCover : FiniteEtale Y := by
  let d := coefficientModelMap c f V.hom
  let : IsFiniteEtale d := MorphismProperty.of_isPullback (P := @IsFiniteEtale)
    (coefficientBaseChange_isPullback c f V.hom).flip V.prop
  exact FiniteEtale.mk d

/-- The coefficient chart is the usual categorical pullback of the cover. -/
noncomputable def coefficientGeometricCoverIso :
    coefficientGeometricCover f V ≅ (FiniteEtale.pullback u).obj V :=
  let h := (coefficientBaseChange_isPullback c f V.hom).flip
  MorphismProperty.Over.isoMk h.isoPullback h.isoPullback_hom_snd

end

/-- The finite fibres of a cartesian cover square agree over the
same geometric point. -/
noncomputable def cartesianCoverFiberEquiv
    {X Y : Scheme} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (u : Y ⟶ X) (y : Spec (.of Ω) ⟶ Y) (V : FiniteEtale X) (W : FiniteEtale Y)
    (e : W ≅ (FiniteEtale.pullback u).obj V) :
    (fiber y).obj W ≃ (fiber (y ≫ u)).obj V :=
  (FintypeCat.equivEquivIso.symm ((fiber y).mapIso e)).trans
    (FintypeCat.equivEquivIso.symm ((pullbackFiberIso u y).app V))

end AnabelianGeometry.WeightFiltration
