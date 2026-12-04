/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CoefficientGeometricCover

/-! # The geometric cover at the same arithmetic fibre point -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

section Cartesian

variable {X Y : Scheme} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (u : Y ⟶ X) (y : Spec (.of Ω) ⟶ Y) (V : FiniteEtale X) (W : FiniteEtale Y)
    (e : W ≅ (FiniteEtale.pullback u).obj V)

/-- A geometric covering point projects to its literal arithmetic
covering point through the cartesian square. -/
theorem cartesianCoverFiberEquiv_left
    (w : (fiber y).obj W) :
    (fiberObjEquivHom _ V (cartesianCoverFiberEquiv u y V W e w)).left =
      (fiberObjEquivHom y W w).left ≫ e.hom.left ≫ pullback.fst V.hom u := by
  let B := (FiniteEtale.pullback u).obj V
  let t := (fiber y).map e.hom w
  change (fiberObjEquivHom (y ≫ u) V ((pullbackFiberIso u y).hom.app V t)).left = _
  have h₁ := pullbackFiberIso_hom_fiberObjEquivHom_left u y V t
  have h₂ : (fiberObjEquivHom y B t).left = (fiberObjEquivHom y W w).left ≫ e.hom.left :=
    congrArg (fun z => z.left) (fiberObjEquivHom_naturality y e.hom w).symm
  exact h₁.trans ((congrArg (· ≫ pullback.fst V.hom u) h₂).trans (Category.assoc _ _ _))

/-- The stabilizer in the original geometric fundamental group is the
preimage of the arithmetic stabilizer of the same point. -/
theorem cartesianCoverFiberEquiv_stabilizer
    [ConnectedSpace Y] [ConnectedSpace X] (w : (fiber y).obj W) :
    MulAction.stabilizer π₁ᵉᵗ(y) w =
      (MulAction.stabilizer π₁ᵉᵗ(y ≫ u) (cartesianCoverFiberEquiv u y V W e w)).comap
        (fundamentalGroupHom u y).toMonoidHom := by
  let a := (fiber y).mapIso e
  let d := (pullbackFiberIso u y).app V
  let w₀ := d.hom (a.hom w)
  have hw : d.inv w₀ = a.hom w := ConcreteCategory.congr_hom d.hom_inv_id (a.hom w)
  have h := pullback_cover_stabilizer_eq_comap u y V w₀
  dsimp only at h
  rw [hw] at h
  refine (Subgroup.ext fun γ => ?_).trans h
  simp only [MulAction.mem_stabilizer_iff]
  have he : a.hom (γ • w) = γ • a.hom w :=
    ConcreteCategory.congr_hom (γ.asIso.hom.naturality e.hom).symm w
  exact ⟨fun hz => he.symm.trans (congrArg a.hom hz),
    fun hz => (ConcreteCategory.bijective_of_isIso a.hom).injective (he.trans hz)⟩

end Cartesian

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (V : FiniteEtale X)

local notation "c" => Spec.algebraMap k κ
local notation "u" => pullback.snd c f
local notation "v" => pullback.snd c (V.hom ≫ f)

/-- The cartesian cover isomorphism preserves the projection to the
original arithmetic covering scheme. -/
theorem coefficientGeometricCoverIso_hom_fst :
    (coefficientGeometricCoverIso (κ := κ) f V).hom.left ≫ pullback.fst V.hom u = v :=
  (coefficientBaseChange_isPullback c f V.hom).flip.isoPullback_hom_fst

end AnabelianGeometry.WeightFiltration
