/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.FieldTheory.Perfect
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Topology.LocallyConstant.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

/-!
# Smooth charts and dimension strata

A standard smooth presentation gives a dimension on its whole chart.
Stacks' fibre dimension comparison identifies these numbers at any
point shared by two charts.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.SmoothDimensionCharts

private theorem dimensionWitness {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : φ.IsStandardSmooth) :
    ∃ d, φ.IsStandardSmoothOfRelativeDimension d := by
  let := φ.toAlgebra
  have h : Algebra.IsStandardSmooth A B := hφ
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := h.out
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

/-- Choose the dimension supplied by a standard smooth presentation. -/
theorem exists_chart {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (n : ℕ) (U : Y.affineOpens) (V : X.affineOpens) (_ : x ∈ V.val) (e : V.val ≤ f ⁻¹ᵁ U.val),
      (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨U, hU, V, hV, hx, le, smooth⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨d, hd⟩ := dimensionWitness _ smooth
  exact ⟨d, ⟨U, hU⟩, ⟨V, hV⟩, hx, le, hd⟩

/-- The whole source chart is a single affine neighborhood for the restricted map. -/
theorem smoothOfRelativeDimension_comp_ι {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (U : Y.affineOpens) (V : X.affineOpens) (e : V.val ≤ f ⁻¹ᵁ U.val)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (V.val.ι ≫ f) := by
  have : IsAffine V.val.toScheme := V.property
  let i := V.val.ι
  have htop : (⊤ : V.val.toScheme.Opens) ≤ (i ≫ f) ⁻¹ᵁ U.val := fun x _ => e x.property
  refine ⟨fun x => ⟨U.val, U.property, ⊤, isAffineOpen_top _, trivial, htop, ?_⟩⟩
  have w : f.appLE U.val V.val e ≫ V.val.topIso.inv = (i ≫ f).appLE U.val ⊤ htop := by
    have hi : V.val.ι.appLE V.val ⊤ V.val.ι_preimage_self.ge = V.val.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    rw [← hi]
    exact Scheme.Hom.appLE_comp_appLE V.val.ι f U.val V.val ⊤ e V.val.ι_preimage_self.ge
  rw [← w]
  exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).1
    _ V.val.topIso.symm.commRingCatIsoToRingEquiv h

/-- Intersecting standard smooth charts give the same dimension. -/
theorem eq_of_isStandardSmoothOfRelativeDimension_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    {n n' : ℕ}
    (U : Y.affineOpens) (V : X.affineOpens) (hx : x ∈ V.val) (e : V.val ≤ f ⁻¹ᵁ U.val)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n)
    (U' : Y.affineOpens) (V' : X.affineOpens) (hx' : x ∈ V'.val) (e' : V'.val ≤ f ⁻¹ᵁ U'.val)
    (h' : (f.appLE U' V' e').hom.IsStandardSmoothOfRelativeDimension n') : n = n' := by
  exact smoothOfRelativeDimension_unique f hx hx'
    (smoothOfRelativeDimension_comp_ι f U V e h)
    (smoothOfRelativeDimension_comp_ι f U' V' e' h')

end AlgebraicGeometry.SmoothDimensionCharts

namespace AlgebraicGeometry

/-- A locally constant dimension on a preconnected source is constant. -/
theorem Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [PreconnectedSpace X] :
    ∃ n : ℕ, SmoothOfRelativeDimension n f := by
  let cm := isCohenMacaulay_fiber_of_smooth f
  obtain ⟨d, hd⟩ := (relativeDimensionFunction f cm).isLocallyConstant.exists_eq_const
  refine ⟨d, Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f d fun x => ?_⟩
  rw [relativeDimensionFunction_apply f cm x]
  exact congrArg (fun k : ℕ => (k : WithBot ℕ∞)) (congrFun hd x)

/-- A single nonempty open determines the dimension on an irreducible source. -/
theorem smoothOfRelativeDimension_of_irreducibleSpace (n : ℕ) {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IrreducibleSpace X] [Smooth f] (V : X.Opens) (hV : (V : Set X).Nonempty)
    [SmoothOfRelativeDimension n (V.ι ≫ f)] : SmoothOfRelativeDimension n f := by
  obtain ⟨m, hm⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} m) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} m)
  have : SmoothOfRelativeDimension m (V.ι ≫ f) := IsZariskiLocalAtSource.comp hm _
  obtain ⟨x, hx⟩ := hV
  have e : m = n :=
    SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension (V.ι ≫ f) ⟨x, hx⟩
  exact e ▸ hm

end AlgebraicGeometry

namespace AlgebraicGeometry.SmoothRelativeDimensionConstancy

variable {X Y : Scheme.{u}}

/-- A common point on standard affine charts determines their dimensions. -/
theorem relativeDimension_eq_of_mem_inter {g : X ⟶ Y} [IsAffine Y]
    {V₁ V₂ : X.Opens} (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂) {n₁ n₂ : ℕ}
    (h₁ : (g.appLE ⊤ V₁ le_top).hom.IsStandardSmoothOfRelativeDimension n₁)
    (h₂ : (g.appLE ⊤ V₂ le_top).hom.IsStandardSmoothOfRelativeDimension n₂)
    {z : X} (hz₁ : z ∈ V₁) (hz₂ : z ∈ V₂) : n₁ = n₂ :=
  SmoothDimensionCharts.eq_of_isStandardSmoothOfRelativeDimension_appLE g z
    ⟨⊤, isAffineOpen_top _⟩ ⟨V₁, hV₁⟩ hz₁ le_top h₁
    ⟨⊤, isAffineOpen_top _⟩ ⟨V₂, hV₂⟩ hz₂ le_top h₂

theorem smoothOfRelativeDimension_of_irreducible_of_nonempty_open
    (g : X ⟶ Y) [IsAffine Y] [Smooth g] [IrreducibleSpace X]
    (n : ℕ) (W : X.Opens) (hWne : (W : Set X).Nonempty)
    (hWg : SmoothOfRelativeDimension n (W.ι ≫ g)) :
    SmoothOfRelativeDimension n g :=
  smoothOfRelativeDimension_of_irreducibleSpace n g W hWne

/-- An open immersion is mono, so restriction of the composite along it recovers the map. -/
theorem morphismProperty_of_comp_isOpenImmersion (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] {Z : Scheme.{u}} (f : X ⟶ Y) (i : Y ⟶ Z) [IsOpenImmersion i]
    (h : P (f ≫ i)) : P f :=
  IsZariskiLocalAtTarget.of_isPullback
    (show IsPullback (𝟙 X) f (f ≫ i) i from
      IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩) h

theorem smoothOfRelativeDimension_of_irreducible_of_isOpenImmersion
    (g : X ⟶ Y) [IsAffine Y] [Smooth g] [IrreducibleSpace X]
    (n : ℕ) {W : Scheme.{u}} (i : W ⟶ X) [IsOpenImmersion i] [Nonempty W]
    (hig : SmoothOfRelativeDimension n (i ≫ g)) :
    SmoothOfRelativeDimension n g := by
  obtain ⟨m, hm⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace g
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} m) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} m)
  have : SmoothOfRelativeDimension m (i ≫ g) := IsZariskiLocalAtSource.comp hm i
  obtain ⟨w⟩ := ‹Nonempty W›
  have e : m = n := SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension (i ≫ g) w
  exact e ▸ hm

universe v

/-- A nonempty finite smooth scheme is locally quasi-finite, hence has dimension zero. -/
theorem not_isStandardSmoothOfRelativeDimension_succ_of_finite
    {k : Type u} [Field k] [PerfectField k]
    {A : Type v} [CommRing A] [Algebra k A] [Nontrivial A] [Module.Finite k A]
    [_root_.IsReduced A] (n : ℕ) :
    ¬ Algebra.IsStandardSmoothOfRelativeDimension (n + 1) k A := by
  intro smooth
  let source : ULift.{v} k ≃+* k := ULift.ringEquiv
  let target : A ≃+* ULift.{u} A := ULift.ringEquiv.symm
  let φ := target.toRingHom.comp ((algebraMap k A).comp source.toRingHom)
  let f := Spec.map (CommRingCat.ofHom φ)
  have finite : φ.Finite := RingHom.Finite.comp target.finite
    (RingHom.Finite.comp (RingHom.finite_algebraMap.mpr ‹Module.Finite k A›) source.finite)
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr finite
  have chart : (algebraMap k A).IsStandardSmoothOfRelativeDimension (n + 1) := by
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact smooth
  have shifted := (RingHom.IsStandardSmoothOfRelativeDimension.equiv target).comp
    (chart.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv source))
  rw [Nat.zero_add, Nat.add_zero] at shifted
  have : SmoothOfRelativeDimension (n + 1) f :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n + 1))
        φ shifted)
  have : Nonempty (Spec (CommRingCat.of (ULift.{u} A))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (ULift.{u} A)))
  exact Nat.succ_ne_zero n
    (SmoothOfRelativeDimension.eq_zero_of_locallyQuasiFinite (n := n + 1) f)

end AlgebraicGeometry.SmoothRelativeDimensionConstancy
