/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSchemePower

/-! # Empty and successor powers of a scheme -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.SchemePower

universe u

variable {S C : Scheme.{u}} {c : C ⟶ S}

/-- The empty product is the base. -/
def emptyPower (c : C ⟶ S) : SchemePower c (Fin 0) where
  obj := S
  base := 𝟙 S
  proj := Fin.elim0
  isPower t := by
    constructor
    · intro x y _
      apply Subtype.ext
      exact ((Category.comp_id _).symm.trans x.property).trans
        ((Category.comp_id _).symm.trans y.property).symm
    · exact fun _ => ⟨⟨t, Category.comp_id t⟩, funext fun i => Fin.elim0 i⟩

variable {n : ℕ} (X : SchemePower c (Fin n))

/-- One further factor is obtained by pullback of the previous power. -/
def succPower : SchemePower c (Fin (n + 1)) where
  obj := pullback c X.base
  base := pullback.snd c X.base ≫ X.base
  proj := Fin.cases ⟨pullback.fst c X.base, pullback.condition⟩
    (fun i => schemeHomOverComp (⟨pullback.snd c X.base, rfl⟩ :
      SchemeHomOver (pullback.snd c X.base ≫ X.base) X.base) (X.proj i))
  isPower t := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply pullback.hom_ext
      · exact congrArg Subtype.val (congrFun h 0)
      · apply X.hom_ext (t := t)
        · rw [Category.assoc]
          exact x.property
        · rw [Category.assoc]
          exact y.property
        intro i
        rw [Category.assoc, Category.assoc]
        exact congrArg Subtype.val (congrFun h i.succ)
    · intro z
      let y := (X.points t).symm (fun i => z i.succ)
      have he : (z 0).val ≫ c = y.val ≫ X.base := (z 0).property.trans y.property.symm
      refine ⟨⟨pullback.lift (z 0).val y.val he, ?_⟩, ?_⟩
      · rw [← Category.assoc, pullback.lift_snd]
        exact y.property
      funext i
      apply Subtype.ext
      cases i using Fin.cases with
      | zero => exact pullback.lift_fst _ _ _
      | succ i =>
        change pullback.lift (z 0).val y.val he ≫ pullback.snd c X.base ≫
          (X.proj i).val = (z i.succ).val
        rw [← Category.assoc, pullback.lift_snd]
        exact X.lift_proj (fun i => z i.succ) i

end AlgebraicGeometry.SchemePower
