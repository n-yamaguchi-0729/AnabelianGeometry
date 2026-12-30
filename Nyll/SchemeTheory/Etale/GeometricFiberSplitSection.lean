/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField

/-!
# Sections over an algebraically closed field

A surjective locally finite type morphism has a section over each
algebraically closed geometric point. The sections of a finite étale
morphism over an algebraically closed field have cardinality equal to
its rank.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (q : Y ⟶ X)
  [LocallyOfFiniteType q] [Surjective q]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (CommRingCat.of Ω) ⟶ X)

/-- The actual base change of a surjective locally finite type morphism
to an algebraically closed geometric point admits a section. -/
theorem exists_geometricFiberSection_of_isAlgClosed :
    ∃ s : Spec (CommRingCat.of Ω) ⟶ pullback q t,
      s ≫ pullback.snd q t = 𝟙 _ := by
  let p := pullback.snd q t
  obtain ⟨s, hs, -⟩ := exists_comp_eq_of_surjective_of_isAlgClosed (K := Ω)
    p (𝟙 _) p (Category.comp_id p) (𝟙 _) (Category.id_comp _)
  exact ⟨s, hs⟩

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- The sections of a finite étale scheme over an algebraically closed field have cardinality
equal to its rank. -/
theorem finite_and_natCard_schemeHomOver_eq_finrank
    {K : Type u} [Field K] [IsAlgClosed K] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of K)) [IsFinite g] [Etale g] :
    Finite (SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) g) ∧
      Nat.card (SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) g) = g.finrank (IsLocalRing.closedPoint
        K) := by
  let r := g.finrank (IsLocalRing.closedPoint K)
  have hr : Stacks.Morphisms.IsFiniteLocallyFreeOfRank g r :=
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq g r).mpr
      fun x => congrArg g.finrank (Subsingleton.elim x (IsLocalRing.closedPoint K))
  exact ⟨(Stacks.Morphisms.finite_and_card_sections_le_of_isFiniteLocallyFreeOfRank g r hr).1,
    Stacks.Morphisms.card_sections_of_etale_of_isAlgClosed g r hr inferInstance⟩

end AlgebraicGeometry
