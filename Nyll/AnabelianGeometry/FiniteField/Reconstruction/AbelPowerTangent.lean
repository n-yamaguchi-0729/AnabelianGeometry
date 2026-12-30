/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSchemePower

/-! # Tangent vectors of a power are tuples of tangent vectors -/

@[expose] public noncomputable section

universe u

open CategoryTheory NeronModelInfra AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.SchemePower

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  {I : Type*} (X : SchemePower c I) (x : SchemeHomOver (𝟙 (Spec (.of K))) X.base)

/-- Restrict a tangent vector to each projection. -/
def tangentCoords (v : TangentPoints X.base x.val K) (i : I) :
    TangentPoints c (X.points _ x i).val K :=
  ⟨v.val ≫ (X.proj i).val,
    by rw [Category.assoc, (X.proj i).property, v.property.1],
    by rw [← Category.assoc, v.property.2, points_val]⟩

/-- A compatible tuple of tangent vectors has a unique simultaneous lift. -/
def tangentEquiv : TangentPoints X.base x.val K ≃
    (∀ i, TangentPoints c (X.points _ x i).val K) := by
  refine Equiv.ofBijective (X.tangentCoords x) ⟨?_, ?_⟩
  · intro v w he
    apply Subtype.ext
    exact X.hom_ext v.property.1 w.property.1
      fun i => congrArg Subtype.val (congrFun he i)
  · intro v
    let z : I → SchemeHomOver (SquareZero.toBase K K) c :=
      fun i => ⟨(v i).val, (v i).property.1⟩
    let y := (X.points _).symm z
    have he : SquareZero.basePoint K K ≫ y.val = x.val := by
      refine X.hom_ext ?_ x.property ?_
      · rw [Category.assoc, y.property, SquareZero.basePoint_toBase]
      intro i
      rw [Category.assoc, show y.val ≫ (X.proj i).val = (v i).val from X.lift_proj z i,
        (v i).property.2, points_val]
    exact ⟨⟨y.val, y.property, he⟩, funext fun i => Subtype.ext (X.lift_proj z i)⟩

theorem tangentEquiv_val (v : TangentPoints X.base x.val K) (i : I) :
    (X.tangentEquiv x v i).val = v.val ≫ (X.proj i).val := rfl

theorem tangentEquiv_constant :
    X.tangentEquiv x (tangentConstant x) = fun i => tangentConstant (X.points _ x i) := by
  funext i
  apply Subtype.ext
  rw [tangentEquiv_val, tangentConstant_val, tangentConstant_val, points_val, Category.assoc]

end AlgebraicGeometry.SchemePower
