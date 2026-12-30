/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Data.Finset.Insert
public import Mathlib.RingTheory.Adjoin.FG
public import Nyll.SchemeTheory.Descent.SubalgebraStages
public import Nyll.SchemeTheory.Descent.SubalgebraStagesIsLimitCone

/-!
# Pullback descent along coefficient subalgebras

The two projections of a pullback stage serve different purposes. The
first compares maps into a fixed target. The second recovers the map
over the smaller coefficient ring once the first component descends.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

namespace SubalgebraStages

variable {A₀ A : Type u} [CommRing A₀] [CommRing A] [Algebra A₀ A]
    {ι : Type u} [Preorder ι] (S : ι →o Subalgebra A₀ A)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀))

/-- All stage pullbacks lie over the original affine base. -/
noncomputable def baseProjection : diagram S f ⟶ (Functor.const ιᵒᵖ).obj (Spec
  (CommRingCat.of A₀)) where
  app i := pullback.fst f (specHom S i.unop) ≫ f
  naturality _ _ h := (diagram_map_fst_assoc S f h f).trans (Category.comp_id _).symm

variable [IsDirected ι (· ≤ ·)] [Nonempty ι] (cover : ∀ a : A, ∃ i, a ∈ S i)

include cover in
/-- Affineness descends along any directed exhaustion of the coefficients. -/
theorem affine_stage [QuasiCompact f] [QuasiSeparated f]
    [IsAffine (pullback f (specHomTop (A := A)))] :
    ∃ i, IsAffine (obj S f i) := by
  have : IsAffine (cone S f).pt := inferInstanceAs (IsAffine (pullback f (specHomTop (A := A))))
  obtain ⟨i, hi⟩ := Scheme.exists_isAffine_of_isLimit (diagram S f) (cone S f)
    (nonempty_isLimit_cone S cover f).some
  exact ⟨i.unop, hi⟩

include cover in
/-- A map into a locally finitely presented target descends to one stage. -/
theorem descend_component [QuasiCompact f] [QuasiSeparated f]
    (g : Y ⟶ Spec (CommRingCat.of A₀)) [LocallyOfFinitePresentation g]
    (a : pullback f (specHomTop (A := A)) ⟶ Y)
    (ha : a ≫ g = pullback.fst f (specHomTop (A := A)) ≫ f) :
    ∃ (i : ιᵒᵖ) (b : obj S f i.unop ⟶ Y),
      (cone S f).π.app i ≫ b = a ∧ b ≫ g = pullback.fst f (specHom S i.unop) ≫ f := by
  refine Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation (diagram S f)
    (baseProjection S f) g (cone S f) (nonempty_isLimit_cone S cover f).some a ?_
  ext i
  exact (cone_π_app_fst_assoc S f i f).trans ha.symm

include cover in
/-- Equality holds at some refinement of each prescribed stage. -/
theorem equal_on_refinement [QuasiCompact f]
    (g : Y ⟶ Spec (CommRingCat.of A₀)) [LocallyOfFiniteType g]
    (a b : X ⟶ Y) (ha : a ≫ g = f) (hb : b ≫ g = f)
    (hab : pullback.fst f (specHomTop (A := A)) ≫ a =
      pullback.fst f (specHomTop (A := A)) ≫ b) (i : ι) :
    ∃ j, i ≤ j ∧ pullback.fst f (specHom S j) ≫ a = pullback.fst f (specHom S j) ≫ b := by
  let p := pullback.fst f (specHom S i)
  obtain ⟨j, h, eq⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (diagram S f) (baseProjection S f) g (cone S f) (nonempty_isLimit_cone S cover f).some
    (i := op i) (p ≫ a) (p ≫ b)
    ((Category.assoc p a g).trans (congrArg (p ≫ ·) ha)).symm
    ((Category.assoc p b g).trans (congrArg (p ≫ ·) hb)).symm
    (((cone_π_app_fst_assoc S f (op i) a).trans hab).trans
      (cone_π_app_fst_assoc S f (op i) b).symm)
  exact ⟨j.unop, h.unop.le, ((diagram_map_fst_assoc S f h a).symm.trans eq).trans
    (diagram_map_fst_assoc S f h b)⟩

end SubalgebraStages

open SubalgebraStages

theorem exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {W : Scheme.{u}} (f : W ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [QuasiSeparated f]
    [IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) := by
  classical
  obtain ⟨i, aff⟩ := affine_stage (finsetStages (A₀ := A₀) s) f (mem_some_finsetStages s)
  exact ⟨finsetStages (A₀ := A₀) s i, fg_finsetStages s i, subset_finsetStages s i, aff⟩

theorem exists_fg_subalgebra_pullback_fst_comp_eq_of_locallyOfFiniteType
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X₁ X₂ : Scheme.{u}} (f₁ : X₁ ⟶ Spec (CommRingCat.of A₀)) (f₂ : X₂ ⟶ Spec (CommRingCat.of A₀))
    [QuasiCompact f₁] [LocallyOfFiniteType f₂]
    (a b : X₁ ⟶ X₂) (ha : a ≫ f₂ = f₁) (hb : b ≫ f₂ = f₁)
    (hab : pullback.fst f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ≫ a =
      pullback.fst f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ≫ b) (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      pullback.fst f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ≫ a =
        pullback.fst f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ≫ b := by
  classical
  obtain ⟨j, _, eq⟩ := equal_on_refinement (finsetStages (A₀ := A₀) s) f₁ (mem_some_finsetStages s)
    f₂ a b ha hb hab ∅
  exact ⟨finsetStages (A₀ := A₀) s j, fg_finsetStages s j, subset_finsetStages s j, eq⟩

theorem exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X₁ X₂ : Scheme.{u}} (f₁ : X₁ ⟶ Spec (CommRingCat.of A₀)) (f₂ : X₂ ⟶ Spec (CommRingCat.of A₀))
    [QuasiCompact f₁] [QuasiSeparated f₁] [LocallyOfFinitePresentation f₂]
    (g : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
      pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))
    (hg : g ≫ pullback.snd f₂ _ = pullback.snd f₁ _) (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ g₀ : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ⟶
          pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))),
        g₀ ≫ pullback.snd f₂ _ = pullback.snd f₁ _ ∧
        ∀ (q₁ : pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
              pullback f₁ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))))
          (q₂ : pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
              pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))),
          q₁ ≫ pullback.fst f₁ _ = pullback.fst f₁ _ →
          q₁ ≫ pullback.snd f₁ _ = pullback.snd f₁ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom)
            →
          q₂ ≫ pullback.fst f₂ _ = pullback.fst f₂ _ →
          q₂ ≫ pullback.snd f₂ _ = pullback.snd f₂ _ ≫ Spec.map (CommRingCat.ofHom T.val.toRingHom)
            →
          q₁ ≫ g₀ = g ≫ q₂ := by
  classical
  let S := finsetStages (A₀ := A₀) s
  let u := specHomTop (A₀ := A₀) (A := A)
  have over : (g ≫ pullback.fst f₂ u) ≫ f₂ = pullback.fst f₁ u ≫ f₁ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hg, pullback.condition]
  obtain ⟨i, b, recovers, base⟩ := descend_component S f₁ (mem_some_finsetStages s)
    f₂ (g ≫ pullback.fst f₂ u) over
  let p := specHom S i.unop
  have compat : b ≫ f₂ = pullback.snd f₁ p ≫ p := base.trans pullback.condition
  let model := pullback.lift b (pullback.snd f₁ p) compat
  refine ⟨S i.unop, fg_finsetStages s i.unop, subset_finsetStages s i.unop,
    model, pullback.lift_snd _ _ _, ?_⟩
  intro q r qfst qsnd rfst rsnd
  have legEq : q = (cone S f₁).π.app i :=
    pullback.hom_ext (qfst.trans (cone_π_app_fst S f₁ i).symm)
      (qsnd.trans (cone_π_app_snd S f₁ i).symm)
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, rfst, legEq]
    exact (congrArg ((cone S f₁).π.app i ≫ ·) (pullback.lift_fst b _ compat)).trans recovers
  · rw [Category.assoc, Category.assoc, rsnd, ← Category.assoc g, hg]
    exact (congrArg (q ≫ ·) (pullback.lift_snd b _ compat)).trans qsnd

end AlgebraicGeometry
