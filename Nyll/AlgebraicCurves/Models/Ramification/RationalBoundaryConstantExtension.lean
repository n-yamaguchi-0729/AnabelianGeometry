/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundaryNonempty

/-! # Rational boundary under constant extension -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Topology

namespace AlgebraicGeometry

universe u

/-- A closed point over an algebraically closed base has one point above it
under any extension of constants, and the upper point is closed. -/
theorem existsUnique_closedPointAbove_constantExtension
    {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [LocallyOfFiniteType c]
    (y : C) (hy : IsClosed ({y} : Set C)) :
    let β := Spec.algebraMap k K
    let Z := pullback c β
    let a := pullback.fst c β
    ∃! z : Z, a z = y ∧ IsClosed ({z} : Set Z) := by
  intro β Z a
  let s := pointOfClosedPoint c y hy
  have hs : s ≫ c = 𝟙 _ := pointOfClosedPoint_comp c y hy
  let _ : IsIso (s ≫ c) := hs.symm ▸ (inferInstance : IsIso (𝟙 (Spec (.of k))))
  let W : Scheme := pullback s a
  let f : W ⟶ Z := pullback.snd s a
  let e : W ⟶ Spec (.of K) :=
    (pullbackRightPullbackFstIso c β s).hom ≫ pullback.snd (s ≫ c) β
  let _ : IsIso e := inferInstanceAs
    (IsIso ((pullbackRightPullbackFstIso c β s).hom ≫ pullback.snd (s ≫ c) β))
  let : Subsingleton ↥W := ⟨fun z z' => e.homeomorph.injective
    (Subsingleton.elim (e z) (e z'))⟩
  have hr₀ : Set.range s = {y} := by
    apply Set.range_eq_singleton
    intro t
    exact pointOfClosedPoint_apply c y hy t
  have hr : Set.range f = a ⁻¹' ({y} : Set C) :=
    (Scheme.Pullback.range_snd s a).trans (congrArg (fun B : Set C => a ⁻¹' B) hr₀)
  let t := e.homeomorph.symm (IsLocalRing.closedPoint K)
  let _ : Nonempty ↥W := ⟨t⟩
  let z := f t
  have hpre : a ⁻¹' ({y} : Set C) = {z} := by
    rw [← hr]
    apply Set.range_eq_singleton
    intro d
    exact congrArg f (Subsingleton.elim d t)
  have hz : a z = y := by
    have h : z ∈ a ⁻¹' ({y} : Set C) := hpre.symm ▸ Set.mem_singleton z
    exact h
  refine ⟨z, ⟨hz, hpre ▸ hy.preimage a.continuous⟩, ?_⟩
  intro z' hz'
  have : z' ∈ a ⁻¹' ({y} : Set C) := hz'.1
  exact Set.mem_singleton_iff.mp (hpre ▸ this)

/-- The same rational boundary points occur in the literal constant extension. -/
noncomputable def closedBoundaryPointsEquiv_of_constantExtension
    {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {C U : Scheme.{u}} [IsIntegral C] [Nonempty U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [LocallyOfFiniteType c]
    (i : U ⟶ C) [IsOpenImmersion i]
    {V : Scheme.{u}} (j : V ⟶ pullback c (Spec.algebraMap k K))
    (hRange : Set.range j = pullback.fst c (Spec.algebraMap k K) ⁻¹' Set.range i) :
    {z : closedPoints (pullback c (Spec.algebraMap k K) : Scheme) // z.val ∉ Set.range j} ≃
      {y : closedPoints C // y.val ∉ Set.range i} := by
  let Z := pullback c (Spec.algebraMap k K)
  let a := pullback.fst c (Spec.algebraMap k K)
  let P := {z : closedPoints Z // z.val ∉ Set.range j}
  let Q := {y : closedPoints C // y.val ∉ Set.range i}
  have hη : genericPoint C ∈ Set.range i := by
    apply ((genericPoint_spec C).mem_open_set_iff i.isOpenEmbedding.isOpen_range).mpr
    simpa only [Set.univ_inter] using Set.range_nonempty i
  have hb (z : P) : a z.val.val ∉ Set.range i := by
    intro hz
    have hm := congrArg (fun T : Set Z => z.val.val ∈ T) hRange
    exact z.property (hm.symm ▸ hz)
  have hClosed (z : P) : IsClosed ({a z.val.val} : Set C) :=
    isClosed_singleton_of_ne_genericPoint c _ (fun h => hb z (h.symm ▸ hη))
  let f (z : P) : Q := ⟨⟨a z.val.val, mem_closedPoints_iff.mpr (hClosed z)⟩, hb z⟩
  apply Equiv.ofBijective f
  constructor
  · intro z z' hz
    have he : a z.val.val = a z'.val.val := congrArg (fun v : Q => v.val.val) hz
    obtain ⟨w, _, hUnique⟩ :=
      existsUnique_closedPointAbove_constantExtension (K := K) c (a z.val.val) (hClosed z)
    have h₁ := hUnique z.val.val ⟨rfl, mem_closedPoints_iff.mp z.val.property⟩
    have h₂ := hUnique z'.val.val ⟨he.symm, mem_closedPoints_iff.mp z'.val.property⟩
    exact Subtype.ext (Subtype.ext (h₁.trans h₂.symm))
  · intro y
    obtain ⟨z, ⟨hza, hz⟩, _⟩ :=
      existsUnique_closedPointAbove_constantExtension (K := K) c y.val.val
        (mem_closedPoints_iff.mp y.val.property)
    let z₀ : closedPoints Z := ⟨z, mem_closedPoints_iff.mpr hz⟩
    have hZ : z₀.val ∉ Set.range j := by
      rw [hRange]
      change a z ∉ Set.range i
      exact hza.symm ▸ y.property
    exact ⟨⟨z₀, hZ⟩, Subtype.ext (Subtype.ext hza)⟩

end AlgebraicGeometry
