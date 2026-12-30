/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.PlacePairClosed
public import Nyll.JacobianVarieties.Picard.TranslatedAbelPoints

/-! # Pairs of translated Abel maps on the product of two curve models -/

public section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AnabelianGeometry.FunctionField

universe u

variable {K F G : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [Field G] [Algebra K G] (M : CurveModel K F) (N : CurveModel K G)
  {J L : Scheme.{u}} (j : J ⟶ Spec (.of K)) (l : L ⟶ Spec (.of K))

/-- Pair two maps on places realized by scheme morphisms. The resulting
product morphism evaluates at the actual pair of rational points. -/
theorem exists_placePair_morphism
    (x : Place K F → SchemeHomOver (𝟙 (Spec (.of K))) j)
    (y : Place K G → SchemeHomOver (𝟙 (Spec (.of K))) l)
    (hx : ∃ a : M.C ⟶ J, a ≫ j = M.toBase ∧
      ∀ P : Place K F, (x P).val = (M.pointEquivPlace.symm P).val ≫ a)
    (hy : ∃ b : N.C ⟶ L, b ≫ l = N.toBase ∧
      ∀ Q : Place K G, (y Q).val = (N.pointEquivPlace.symm Q).val ≫ b) :
    ∃ t : pullback M.toBase N.toBase ⟶ pullback j l,
      ∀ P Q, placePair M N P Q ≫ t =
        pullback.lift (x P).val (y Q).val ((x P).property.trans (y Q).property.symm) := by
  obtain ⟨a, ha, hP⟩ := hx
  obtain ⟨b, hb, hQ⟩ := hy
  let f := pullback.fst M.toBase N.toBase
  let g := pullback.snd M.toBase N.toBase
  have h : (f ≫ a) ≫ j = (g ≫ b) ≫ l := by
    rw [Category.assoc, Category.assoc, ha, hb]
    exact pullback.condition
  refine ⟨pullback.lift (f ≫ a) (g ≫ b) h, ?_⟩
  intro P Q
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hP]
    exact placePair_fst_assoc M N P Q a
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hQ]
    exact placePair_snd_assoc M N P Q b

/-- The product of two translates of the Abel maps is algebraic in the
same coordinates in which the Jacobian addition maps are algebraic. -/
theorem exists_placePair_translatedAbelMorphism
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)
    (d : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) l)
    (x : Place K F → A) (y : Place K G → B)
    (hx : ∀ u, ∃ a : M.C ⟶ J, a ≫ j = M.toBase ∧
      ∀ P : Place K F, (e (u + x P)).val = (M.pointEquivPlace.symm P).val ≫ a)
    (hy : ∀ v, ∃ b : N.C ⟶ L, b ≫ l = N.toBase ∧
      ∀ Q : Place K G, (d (v + y Q)).val = (N.pointEquivPlace.symm Q).val ≫ b)
    (u : A) (v : B) :
    ∃ t : pullback M.toBase N.toBase ⟶ pullback j l, ∀ P Q,
      placePair M N P Q ≫ t = pullback.lift (e (u + x P)).val (d (v + y Q)).val
        ((e (u + x P)).property.trans (d (v + y Q)).property.symm) :=
  exists_placePair_morphism M N j l (fun P => e (u + x P)) (fun Q => d (v + y Q))
    (hx u) (hy v)

end AnabelianGeometry.FunctionField
