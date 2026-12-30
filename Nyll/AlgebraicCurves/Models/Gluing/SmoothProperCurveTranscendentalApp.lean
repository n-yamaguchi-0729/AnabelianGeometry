/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # Detecting transcendence by the principal open on a fibre -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve

private theorem chart_meets_fiber {R : Type u} [CommRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 _) c) (U : C.Opens)
    (h : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base) (y : Spec (.of R)) :
    ∃ x : C, x ∈ U ∧ c.base x = y := by
  have integral : IsIntegral (c.fiber y) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := c))
      _ ((Spec (.of R)).fromSpecResidueField y)
  have retract (t) : t = c.base (ε.val.base t) := by
    have e := Scheme.Hom.comp_apply ε.val c t
    rw [ε.property] at e
    exact e
  by_contra empty
  have constant (z : c.fiber y) : (c.fiberι y).base z = ε.val.base y := by
    have baseEq : c.base ((c.fiberι y).base z) = y := by
      have mem : (c.fiberι y).base z ∈ Set.range (c.fiberι y).base := ⟨z, rfl⟩
      rw [Scheme.Hom.range_fiberι] at mem
      exact mem
    have hr : (c.fiberι y).base z ∈ Set.range ε.val.base :=
      not_not.mp (fun hn => empty ⟨_, (h _).mpr hn, baseEq⟩)
    obtain ⟨t, ht⟩ := hr
    rw [← ht] at baseEq ⊢
    exact congrArg ε.val.base ((retract t).trans baseEq)
  have single : Subsingleton (c.fiber y) :=
    ⟨fun a b => (c.fiberι y).isEmbedding.injective ((constant a).trans (constant b).symm)⟩
  have bc : MorphismProperty.IsStableUnderBaseChange
      (fun {X Y : Scheme.{u}} (m : X ⟶ Y) => SmoothOfRelativeDimension 1 m) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  have hf : SmoothOfRelativeDimension 1 (c.fiberToSpecResidueField y) :=
    bc.of_isPullback (IsPullback.of_hasPullback c _) inferInstance
  have dim := @topologicalKrullDim_eq_of_smoothOfRelativeDimension _ _ (c.fiber y)
    (c.fiberToSpecResidueField y) 1 hf inferInstance
  rw [topologicalKrullDim_eq_zero_of_subsingleton, Nat.cast_one] at dim
  exact zero_ne_one dim

private theorem transcendental_of_boundary {K : Type u} [Field K]
    {X : Scheme.{u}} [IsIntegral X] {W : X.Opens} [Algebra K Γ(X, W)]
    (a : Γ(X, W)) (inside : genericPoint X ∈ X.basicOpen a)
    (boundary : X.basicOpen a ≠ W) : Transcendental K a := by
  have inhabited : Nonempty W := ⟨⟨_, X.basicOpen_le a inside⟩⟩
  have domain : IsDomain Γ(X, W) := IsIntegral.component_integral W
  intro alg
  apply boundary
  apply Scheme.basicOpen_of_isUnit
  apply (isAlgebraic_iff_isIntegral.mp alg).isUnit
  intro zero
  rw [zero, Scheme.basicOpen_zero] at inside
  exact inside

private theorem chart_ne_top {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (q : X ⟶ Spec (.of K)) [IsProper q] {W : X.Opens} (a : Γ(X, W))
    (inside : genericPoint X ∈ X.basicOpen a) (boundary : X.basicOpen a ≠ W) :
    W ≠ ⊤ := by
  intro eq
  subst W
  have nz : a ≠ 0 := fun h => by rw [h, Scheme.basicOpen_zero] at inside; exact inside
  obtain ⟨b, hb⟩ := (isField_of_universallyClosed K q).mul_inv_cancel nz
  exact boundary (Scheme.basicOpen_of_isUnit _ ⟨⟨a, b, hb, (mul_comm b a).trans hb⟩, rfl⟩)

theorem transcendental_app_of_twoChart_of_section_mem
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U V : C.Opens) (hUV : U ⊔ V = ⊤)
    (hUε : ∀ x : C, x ∈ U ↔ x ∉ Set.range ε.val.base) (hεV : ∀ x ∈ Set.range ε.val.base, x ∈ V)
    (f : Γ(C, U)) (g : Γ(C, V))
    (hf : U ⊓ V = C.basicOpen f) (hg : U ⊓ V = C.basicOpen g)
    (_hfg : (C.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom f *
      (C.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom g = 1) :
    (∀ (K : Type u) [Field K] [Algebra R K],
        let _ := Scheme.TwoAffineOpenCover.algebraOfHom
          (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
          ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)) ⁻¹ᵁ U);
        Transcendental K (((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)).app U).hom f)) ∧
      (∀ (K : Type u) [Field K] [Algebra R K],
        let _ := Scheme.TwoAffineOpenCover.algebraOfHom
          (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
          ((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)) ⁻¹ᵁ V);
        Transcendental K (((pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K)).app V).hom
          g)) := by
  have pair (K : Type u) [Field K] [Algebra R K] :
      let s := Scheme.TwoAffineOpenCover.specMap R K
      let π := pullback.fst c s
      let _ := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd c s) (π ⁻¹ᵁ U)
      let _ := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd c s) (π ⁻¹ᵁ V)
      Transcendental K ((π.app U).hom f) ∧ Transcendental K ((π.app V).hom g) := by
    intro s π A B
    have integral : IsIntegral (pullback c s) :=
      pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := c)) K s
    let t : Spec (.of K) := IsLocalRing.closedPoint K
    let y := s.base t
    obtain ⟨x, hx, eq⟩ := chart_meets_fiber c ε U hUε y
    obtain ⟨a, ha, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := s) x t eq
    have sec : c.base (ε.val.base y) = y := by
      have e := Scheme.Hom.comp_apply ε.val c y
      rw [ε.property] at e
      exact e.symm
    obtain ⟨b, hb, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := s) _ t sec
    change π.base a = x at ha
    change π.base b = ε.val.base y at hb
    have m : b ∈ π ⁻¹ᵁ V := show π.base b ∈ V from hb.symm ▸ hεV _ ⟨y, rfl⟩
    have n : b ∉ π ⁻¹ᵁ U := fun h => (hUε _).mp h ⟨y, hb.symm⟩
    have common : genericPoint ↥(Limits.pullback c s) ∈ π ⁻¹ᵁ (U ⊓ V) :=
      ⟨((genericPoint_spec _).mem_open_set_iff (π ⁻¹ᵁ U).isOpen).mpr
        ⟨a, trivial, show π.base a ∈ U from ha.symm ▸ hx⟩,
       ((genericPoint_spec _).mem_open_set_iff (π ⁻¹ᵁ V).isOpen).mpr ⟨b, trivial, m⟩⟩
    have left := common
    rw [hf, Scheme.preimage_basicOpen] at left
    rw [hg, Scheme.preimage_basicOpen] at common
    have bd : (pullback c s).basicOpen ((π.app V).hom g) ≠ π ⁻¹ᵁ V := by
      rw [← Scheme.preimage_basicOpen, ← hg]
      exact fun h => n (show b ∈ π ⁻¹ᵁ (U ⊓ V) from h.symm ▸ m).1
    refine ⟨transcendental_of_boundary _ left ?_, transcendental_of_boundary _ common bd⟩
    rw [← Scheme.preimage_basicOpen, ← hf]
    intro eq
    apply chart_ne_top (pullback.snd c s) _ common bd
    have le : π ⁻¹ᵁ U ≤ π ⁻¹ᵁ V := le_trans (le_of_eq eq.symm) (π.preimage_mono inf_le_right)
    rw [← sup_eq_right.mpr le, ← Scheme.Hom.preimage_sup, hUV]
    rfl
  exact ⟨fun K _ _ => (pair K).1, fun K _ _ => (pair K).2⟩

end AlgebraicGeometry.SmoothProperCurve
