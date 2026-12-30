module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticCoverGeometricComponent
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ConstantFieldTower
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback

/-! # The same finite-stage cover on the original geometric curve -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] (E : IntermediateField k κ)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

local notation "b" => Spec.algebraMap k E
local notation "bκ" => Spec.algebraMap k κ
local notation "ψ" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (IntermediateField.val E)))
local notation "qE" => Limits.pullback.fst b f
local notation "aE" => Limits.pullback.snd b f

variable (W : FiniteEtale (Limits.pullback (Spec.algebraMap k E) f))

/-- The base change of the actual finite-stage cover, with target the original
geometric curve under the literal tower isomorphism. -/
def finiteStageGeometricCoverMap : Limits.pullback ψ (W.hom ≫ qE) ⟶ Limits.pullback bκ f :=
  let a : Limits.pullback ψ (W.hom ≫ qE) ⟶ Limits.pullback ψ qE :=
    coefficientModelMap ψ qE W.hom
  let e : Limits.pullback ψ qE ≅ Limits.pullback bκ f := constantFieldTowerIso k κ E X f
  a ≫ e.hom

/-- Its projection back to the original arithmetic curve is the actual
covering map followed by the original finite constant projection. -/
theorem finiteStageGeometricCoverMap_comp :
    finiteStageGeometricCoverMap k κ E f W ≫ Limits.pullback.snd bκ f =
      Limits.pullback.snd ψ (W.hom ≫ qE) ≫ W.hom ≫ aE := by
  have hp : coefficientModelMap ψ qE W.hom ≫ Limits.pullback.snd ψ qE =
      Limits.pullback.snd ψ (W.hom ≫ qE) ≫ W.hom := Limits.pullback.lift_snd _ _ _
  rw [finiteStageGeometricCoverMap, Category.assoc, constantFieldTowerIso_hom_snd,
    ← Category.assoc, hp, Category.assoc]

instance finiteStageGeometricCoverMap_isFiniteEtale :
    IsFiniteEtale (finiteStageGeometricCoverMap k κ E f W) := by
  let : IsFiniteEtale W.hom := W.prop
  let : IsFiniteEtale (coefficientModelMap ψ qE W.hom) :=
    MorphismProperty.of_isPullback (P := @IsFiniteEtale)
      (coefficientBaseChange_isPullback ψ qE W.hom).flip (inferInstance : IsFiniteEtale W.hom)
  let e := constantFieldTowerIso k κ E X f
  have he : IsFiniteEtale e.hom := ⟨⟩
  exact MorphismProperty.comp_mem (show MorphismProperty Scheme.{u} from @IsFiniteEtale)
    (coefficientModelMap ψ qE W.hom) e.hom inferInstance he

/-- The pointed geometric cover lies above the same original arithmetic
point on the finite-stage cover. -/
theorem exists_finiteStageGeometricCoverPoint [IsSepClosure E κ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ W.left) :
    ∃ z : Spec (.of Ω) ⟶ Limits.pullback ψ (W.hom ≫ qE),
      z ≫ Limits.pullback.snd ψ (W.hom ≫ qE) = y :=
  exists_geometricPoint_lift_constant E κ (W.hom ≫ qE) y

end AlgebraicGeometry.FiniteEtale
