/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor

/-! # Extension of the two marked fibres of a Picard family -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

/-- No choice of algebra structure is needed for the change of ground point. -/
theorem IsAlgEquivZero.changeGroundPoint {k K : Type u} [Field k] [Field K]
    {A : Scheme.{u}} {a : A ⟶ Spec (.of k)} {L : A.Modules} (hL : IsAlgEquivZero a L)
    (i : Spec (.of K) ⟶ Spec (.of k)) :
    IsAlgEquivZero (pullback.snd a i) ((Scheme.Modules.pullback (pullback.fst a i)).obj L) := by
  obtain ⟨T, t, ft, gi, M, inv, x, y, ⟨ex⟩, ⟨ey⟩⟩ := hL
  let b := pullback.snd a i
  let u := pullback.snd t i
  let family := pullback.map b u a t (pullback.fst a i) (pullback.fst t i) i
    pullback.condition.symm pullback.condition.symm
  let fibre := pullback.map b (𝟙 _) a (𝟙 _) (pullback.fst a i) i i
    pullback.condition.symm ((Category.id_comp i).trans (Category.comp_id i).symm)
  let extend : SchemeHomOver (𝟙 _) t → SchemeHomOver (𝟙 _) u :=
    fun z => ⟨pullback.lift (i ≫ z.val) (𝟙 _)
      (by rw [Category.assoc, z.property, Category.comp_id, Category.id_comp]),
      pullback.lift_snd _ _ _⟩
  have commute (z : SchemeHomOver (𝟙 _) t) :
      baseChangeSnd b (extend z) ≫ family = fibre ≫ baseChangeSnd a z := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, baseChangeSnd_over_curve, pullback.lift_fst,
        pullback.lift_fst, ← Category.assoc, baseChangeSnd_over_curve]
    · rw [Category.assoc, Category.assoc, baseChangeSnd_over_test, pullback.lift_snd,
        ← Category.assoc, baseChangeSnd_over_test, ← Category.assoc, pullback.lift_snd]
      simp only [extend, Category.assoc, pullback.lift_fst]
  let compare := fun z => Stacks.Cech.pullbackSquareIso _ _ _ _ (commute z) M
  refine ⟨_, u, MorphismProperty.of_isPullback (IsPullback.of_hasPullback t i) ft,
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t i) gi, _, inv.pullback family,
    extend x, extend y, ⟨compare x ≪≫ (Scheme.Modules.pullback fibre).mapIso ex ≪≫
      Scheme.Modules.pullbackUnitIso fibre⟩, ⟨compare y ≪≫
      (Scheme.Modules.pullback fibre).mapIso ey ≪≫ ?_⟩⟩
  exact Stacks.Cech.pullbackSquareIso _ _ _ fibre (pullback.lift_fst _ _ _) L

theorem IsAlgEquivZero.baseChange
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    {A : Scheme.{u}} (a : A ⟶ Spec (CommRingCat.of k)) {L : A.Modules} (hL : IsAlgEquivZero a L) :
    IsAlgEquivZero (pullback.snd a (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      ((Scheme.Modules.pullback
        (pullback.fst a (Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj L) :=
  hL.changeGroundPoint (Spec.map (CommRingCat.ofHom (algebraMap k K)))

end AlgebraicGeometry.RelPicard
