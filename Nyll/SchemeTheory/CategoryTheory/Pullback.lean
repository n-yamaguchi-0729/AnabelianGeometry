/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The pullback square for a base-change map
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CategoryTheory.Proofs
namespace CategoryTheory_IsPullback_fst_pullbackMap_of_comp_eq

universe v w u

open _root_.CategoryTheory _root_.CategoryTheory.Limits

theorem _root_.CategoryTheory.IsPullback.fst_pullbackMap_of_comp_eq {C : Type w} [Category.{v} C]
  {X X' S T : C}
    (f : X ⟶ S) (f' : X' ⟶ S) (t : T ⟶ S) (π : X' ⟶ X) (hπ : π ≫ f = f')
    [HasPullback f t] [HasPullback f' t] :
    IsPullback (pullback.fst f' t)
      (pullback.map f' t f t π (𝟙 T) (𝟙 S)
        (by rw [Category.comp_id, hπ]) (by rw [Category.comp_id, Category.id_comp]))
      π (pullback.fst f t) := by
  have hbig : IsPullback (pullback.fst f' t) (pullback.snd f' t) (π ≫ f) t := by
    rw [hπ]
    exact IsPullback.of_hasPullback f' t
  let hbase := IsPullback.of_hasPullback f t
  have hmap :
      pullback.map f' t f t π (𝟙 T) (𝟙 S)
          (by rw [Category.comp_id, hπ]) (by rw [Category.comp_id, Category.id_comp]) =
        hbase.lift (pullback.fst f' t ≫ π) (pullback.snd f' t)
          (by rw [Category.assoc, hπ, pullback.condition]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, IsPullback.lift_fst]
    · rw [pullback.lift_snd, Category.comp_id, IsPullback.lift_snd]
  rw [hmap]
  exact hbig.of_bot' hbase
end CategoryTheory_IsPullback_fst_pullbackMap_of_comp_eq
end AlgebraicCurves.Foundations.CategoryTheory.Proofs
end ProofImplementation

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.IsPullback

universe v w

/-- The pullback of two objects over a base commutes with base change, along the
specified comparison map between the pullbacks. -/
theorem pullbackMap_of_baseChange {C : Type w} [Category.{v} C]
    {S S' A' B' A B : C} {f' : A' ⟶ S} {g' : B' ⟶ S} {ι : S' ⟶ S}
    {f : A ⟶ S'} {g : B ⟶ S'} {a : A ⟶ A'} {b : B ⟶ B'}
    [HasPullback f g] [HasPullback f' g']
    (ha : IsPullback a f f' ι) (hb : IsPullback b g g' ι) :
    IsPullback (pullback.map f g f' g' a b ι ha.w.symm hb.w.symm)
      (pullback.fst f g ≫ f) (pullback.fst f' g' ≫ f') ι := by
  have hbig : IsPullback (pullback.fst f g ≫ a) (pullback.snd f g) f' (b ≫ g') := by
    rw [hb.w]
    exact (IsPullback.of_hasPullback f g).paste_horiz ha
  let hbase := IsPullback.of_hasPullback f' g'
  let m := pullback.map f g f' g' a b ι ha.w.symm hb.w.symm
  have hmap : m = hbase.lift (pullback.fst f g ≫ a) (pullback.snd f g ≫ b)
      (by rw [hbig.w, Category.assoc]) := by
    dsimp only [m]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, IsPullback.lift_fst]
    · rw [pullback.lift_snd, IsPullback.lift_snd]
  have htop : IsPullback m (pullback.snd f g) (pullback.snd f' g') b := by
    rw [hmap]
    exact hbig.of_right' hbase
  rw [pullback.condition (f := f) (g := g), pullback.condition (f := f') (g := g')]
  exact htop.paste_vert hb

end CategoryTheory.IsPullback
