/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.SpreadingOut
public import StacksFrontier.AlgebraicGeometry.Quot.StableReduction.Glueing.WideSpan

/-! # Gluing along a common open and extending a germ

Use the wide span construction of Stacks. A point shared by distinct charts
can only come from the central object of that diagram.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.WideSpanGlue

variable {J : Type u} {W : Scheme.{u}} (U : J → Scheme.{u}) (f : ∀ i, W ⟶ U i)
  [∀ i, IsOpenImmersion (f i)]

/-- The central object is the only common predecessor of distinct leaves. -/
theorem common_predecessor {k : WidePushoutShape J} {i j : J} (hne : i ≠ j)
    (a : WidePushoutShape.Hom k (some i)) (b : WidePushoutShape.Hom k (some j)) : k = none := by
  cases a with
  | init => rfl
  | id =>
    cases b
    exact (hne rfl).elim

theorem chart_intersection {i j : J} (hne : i ≠ j) :
    Set.range (ι U f i).base ∩ Set.range (ι U f j).base = Set.range (f i ≫ ι U f i).base := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have goes : ι U f i a = ι U f j b := ha.trans hb.symm
    obtain ⟨k, r, s, w, hr, _⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram U f) (i := some i) (j := some j)
        (xi := a) (xj := b)).mp goes
    obtain rfl := common_predecessor hne r s
    rw [← ι_none_eq]
    exact ⟨w, (congrArg (fun m : W ⟶ glued U f => m w)
      (colimit.w (diagram U f) r).symm).trans ((congrArg (ι U f i).base hr).trans ha)⟩
  · rintro _ ⟨w, rfl⟩
    refine ⟨⟨f i w, rfl⟩, f j w, ?_⟩
    exact congrArg (fun m : W ⟶ glued U f => m w) (glue_condition U f j i)

/-- The leaves form a cover, so maps out of the gluing are determined there. -/
noncomputable def chartCover [Nonempty J] : (glued U f).OpenCover :=
  Scheme.Cover.mkOfCovers J U (ι U f) (ι_jointly_surjective U f)

end AlgebraicGeometry.WideSpanGlue

theorem _root_.AlgebraicGeometry.Scheme.exists_glue_forall_isOpenImmersion_of_forall_isOpenImmersion
    (W : Scheme.{u}) {ι : Type u} [Nonempty ι] (U : ι → Scheme.{u}) (f : ∀ i, W ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    ∃ (Y : Scheme.{u}) (g : ∀ i, U i ⟶ Y),
      (∀ i, IsOpenImmersion (g i)) ∧
      (∀ i j, f i ≫ g i = f j ≫ g j) ∧
      (⋃ i, Set.range (g i).base = Set.univ) ∧
      (∀ i j, i ≠ j → Set.range (g i).base ∩ Set.range (g j).base = Set.range (f i ≫ g i).base) ∧
      (∀ (Z : Scheme.{u}) (h : ∀ i, U i ⟶ Z), (∀ i j, f i ≫ h i = f j ≫ h j) →
        ∃! k : Y ⟶ Z, ∀ i, g i ≫ k = h i) := by
  refine ⟨WideSpanGlue.glued U f, WideSpanGlue.ι U f, fun _ => inferInstance,
    WideSpanGlue.glue_condition U f, ?_, fun _ _ e => WideSpanGlue.chart_intersection U f e, ?_⟩
  · apply Set.eq_univ_of_forall
    exact fun x => Set.mem_iUnion.mpr (WideSpanGlue.ι_jointly_surjective U f x)
  · intro Z h agree
    obtain ⟨i⟩ := ‹Nonempty ι›
    let k := WideSpanGlue.desc U f h (f i ≫ h i) (fun j => agree j i)
    have fac (j : ι) : WideSpanGlue.ι U f j ≫ k = h j :=
      WideSpanGlue.ι_desc U f h (f i ≫ h i) (fun l => agree l i) j
    refine ⟨k, fac, fun m hm => ?_⟩
    exact Scheme.Cover.hom_ext (WideSpanGlue.chartCover U f) m k
      (fun j => (hm j).trans (fac j).symm)

theorem _root_.AlgebraicGeometry.Scheme.exists_opens_extension_of_fromSpecStalk
    {S G H : Scheme.{u}} (sG : G ⟶ S) (sH : H ⟶ S) [LocallyOfFiniteType sH]
    (η : G) [G.IsGermInjectiveAt η]
    (w : Spec (G.presheaf.stalk η) ⟶ H) (hw : w ≫ sH = G.fromSpecStalk η ≫ sG) :
    ∃ (U : G.Opens) (hη : η ∈ U) (v : (U : Scheme.{u}) ⟶ H),
      v ≫ sH = U.ι ≫ sG ∧ U.fromSpecStalkOfMem η hη ≫ v = w :=
  (spread_out_of_isGermInjective' sG sH w hw).imp fun _ h =>
    h.imp fun _ extension => extension.imp fun _ eq => ⟨eq.2, eq.1.symm⟩
