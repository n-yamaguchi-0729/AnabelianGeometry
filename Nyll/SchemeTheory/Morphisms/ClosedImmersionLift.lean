/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Properties
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Morphisms.SectionRigidity
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift

/-!
# Factoring a map from a reduced scheme through a closed immersion

Set-theoretic containment suffices for factorization from a reduced scheme by
Stacks Tag 0356. In particular this applies to points valued in any field.

Over an algebraically closed field, injectivity on rational points identifies a map
with a closed immersion if the two maps have the same factorizations from test schemes.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.IsClosedImmersion

/-- A map from a reduced scheme factors through a closed immersion if its image
is contained in the closed subscheme's image. -/
lemma exists_lift_of_isReduced_of_range_subset
    {X Z Y : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (f : Y ⟶ X) [IsReduced Y] (h : Set.range f ⊆ Set.range i) :
    ∃ g : Y ⟶ Z, g ≫ i = f :=
  ⟨liftOfReduced i f h, liftOfReduced_fac i f h⟩

/-- The factorization through a closed immersion is unique. -/
theorem existsUnique_comp_eq_of_range_subset_of_isReduced
    {X Y T : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i] (f : T ⟶ X) [IsReduced T]
    (H : Set.range f.base ⊆ Set.range i.base) :
    ∃! g : T ⟶ Y, g ≫ i = f := by
  obtain ⟨g, hg⟩ := exists_lift_of_isReduced_of_range_subset i f H
  exact ⟨g, hg, fun k hk => (cancel_mono i).mp (hk.trans hg.symm)⟩

end AlgebraicGeometry.IsClosedImmersion

namespace AlgebraicGeometry

open NeronModelInfra in
/-- A map with the same factorizations as a closed immersion is itself a closed immersion
when rational points detect the required inverse. -/
theorem SchemeHomOver.isClosedImmersion_of_iff_exists_comp_eq_of_injective
    {k : Type u} [Field k] [IsAlgClosed k] {G D K : Scheme.{u}}
    (g : G ⟶ Spec (CommRingCat.of k)) [IsReduced G] [LocallyOfFiniteType g] [Flat g] [IsSeparated g]
    (d : D ⟶ Spec (CommRingCat.of k)) (f : SchemeHomOver g d) (j : K ⟶ D) [IsClosedImmersion j]
    (hpts : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (a : SchemeHomOver t d),
      (∃ b : T ⟶ K, b ≫ j = a.val) ↔ ∃ y : SchemeHomOver t g,
        NeronModelInfra.schemeHomOverComp y f =
        a)
    (hinj : ∀ y y' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g,
      NeronModelInfra.schemeHomOverComp y f = NeronModelInfra.schemeHomOverComp y' f → y = y') :
    IsClosedImmersion f.val := by
  obtain ⟨b, hb⟩ := (hpts g f).mpr ⟨schemeHomOverId g, Subtype.ext (Category.id_comp _)⟩
  obtain ⟨σ, hσ⟩ := (hpts (j ≫ d) ⟨j, rfl⟩).mp ⟨𝟙 K, Category.id_comp _⟩
  have hσ' : σ.val ≫ f.val = j := congrArg Subtype.val hσ
  have hbσ_over : (b ≫ σ.val) ≫ g = g := by
    rw [Category.assoc, σ.property, ← Category.assoc, hb, f.property]
  have hbσ : (b ≫ σ.val) ≫ f.val = f.val := by
    rw [Category.assoc, hσ', hb]
  have hleft : b ≫ σ.val = 𝟙 G := by
    apply ext_of_forall_comp_eq_of_isAlgClosed g g hbσ_over (Category.id_comp g)
    intro t ht
    let x : SchemeHomOver (𝟙 _) g := ⟨t, ht⟩
    let x' : SchemeHomOver (𝟙 _) g :=
      ⟨t ≫ b ≫ σ.val, by rw [Category.assoc, hbσ_over, ht]⟩
    have heq : schemeHomOverComp x' f = schemeHomOverComp x f := Subtype.ext (by
      change (t ≫ (b ≫ σ.val)) ≫ f.val = t ≫ f.val
      rw [Category.assoc, hbσ])
    simpa only [x', x, Category.comp_id] using congrArg Subtype.val (hinj x' x heq)
  have hright : σ.val ≫ b = 𝟙 K := by
    rw [← cancel_mono j, Category.assoc, hb, hσ', Category.id_comp]
  have : IsIso b := ⟨σ.val, hleft, hright⟩
  rw [← hb]
  infer_instance

end AlgebraicGeometry
