/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import StacksFrontier.RingTheory.DiscreteValuationRing.BaseChangeClosure
import Nyll.SchemeTheory.Morphisms.DominantBaseChange
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent
import StacksFrontier.AlgebraicGeometry.Descent.SmoothFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

/-!
# Detecting smooth relative dimension on the base and on the source

The Stacks dimension function is locally constant for a smooth morphism.
Its value is unchanged by base change, so a dense set of points suffices.
For composition, restrict the second map to its dimension strata and
compare dimensions after pulling them back along the first map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace SchemeTheory.Smoothness.GenericRelativeDimension.GenericSpread

theorem bot_mem_of_isOpen {R : Type u} [CommRing R] [IsDomain R] {O : Set (PrimeSpectrum R)}
    (hO : IsOpen O) {p : PrimeSpectrum R} (hp : p ∈ O) :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ O := by
  have h : (⊥ : PrimeSpectrum R) ⤳ p :=
    specializes_iff_mem_closure.mpr ((PrimeSpectrum.le_iff_mem_closure ⊥ p).mp bot_le)
  exact h.mem_open hO hp

end SchemeTheory.Smoothness.GenericRelativeDimension.GenericSpread

namespace AlgebraicGeometry

/-- The dimension stratum through a point is a smooth neighborhood of fixed dimension. -/
theorem Smooth.exists_mem_and_smoothOfRelativeDimension_opensInclusion_comp
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (V : X.Opens) (d : ℕ), x ∈ V ∧ SmoothOfRelativeDimension d (V.ι ≫ f) := by
  let cm := isCohenMacaulay_fiber_of_smooth f
  let d := relativeDimensionFunction f cm x
  exact ⟨relativeDimensionOpen f cm d, d, (mem_relativeDimensionOpen f cm d x).mpr rfl,
    smoothOfRelativeDimension_relativeDimensionOpen f d⟩

private theorem dimension_of_dense_pullback {P X Y Z : Scheme.{u}}
    {i : P ⟶ X} {j : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback i j f g) [Smooth f] [IsDominant i] (n : ℕ)
    [SmoothOfRelativeDimension n j] : SmoothOfRelativeDimension n f := by
  let cm := isCohenMacaulay_fiber_of_smooth f
  let d := relativeDimensionFunction f cm
  have eq : (d : X → ℕ) = fun _ => n := by
    apply i.denseRange.equalizer d.continuous continuous_const
    funext p
    have h := (topologicalKrullDimAt_fiber_eq_of_isPullback sq p).symm.trans
      (fiberDimensionAt_eq_of_smoothOfRelativeDimension j n p)
    rw [relativeDimensionFunction_apply f cm (i p)] at h
    change d (i p) = n
    exact_mod_cast h
  refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f n fun x => ?_
  rw [relativeDimensionFunction_apply f cm x]
  exact congrArg (fun k : ℕ => (k : WithBot ℕ∞)) (congrFun eq x)

/-- Smoothness descends by fpqc locality and the dimension by surjectivity. -/
theorem SmoothOfRelativeDimension.of_isPullback_of_flat_of_surjective (n : ℕ)
    {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (H : IsPullback fst snd f g) [Flat f] [Surjective f] [QuasiCompact f]
    [SmoothOfRelativeDimension n fst] : SmoothOfRelativeDimension n g := by
  have : Smooth g := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) H
    ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ (SmoothOfRelativeDimension.smooth n fst)
  have : Surjective snd := MorphismProperty.of_isPullback (P := @Surjective) H inferInstance
  exact dimension_of_dense_pullback H.flip n

/-- A surjective smooth map adds its dimension on every stratum of the target. -/
theorem SmoothOfRelativeDimension.of_comp_of_smoothOfRelativeDimension_of_surjective
    {X Y Z : Scheme.{u}} [Nonempty X] (f : X ⟶ Y) (g : Y ⟶ Z) (a b : ℕ)
    [SmoothOfRelativeDimension a (f ≫ g)] [SmoothOfRelativeDimension b f]
    [Surjective f] [Smooth g] :
    SmoothOfRelativeDimension (a - b) g ∧ b ≤ a := by
  have atPoint (y : Y) :
      ∃ (U : Y.Opens) (d : ℕ), y ∈ U ∧ SmoothOfRelativeDimension d (U.ι ≫ g) ∧ b + d = a := by
    obtain ⟨U, d, hy, hd⟩ := Smooth.exists_mem_and_smoothOfRelativeDimension_opensInclusion_comp g y
    obtain ⟨x, hx⟩ := f.surjective y
    obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := U.ι) (g := f) ⟨y, hy⟩ x hx.symm
    have h : SmoothOfRelativeDimension (b + d) (pullback.snd U.ι f ≫ f ≫ g) := by
      rw [← Category.assoc, ← pullback.condition, Category.assoc]
      infer_instance
    have h' : SmoothOfRelativeDimension a (pullback.snd U.ι f ≫ f ≫ g) := by
      have h0 : SmoothOfRelativeDimension (0 + a) (pullback.snd U.ι f ≫ f ≫ g) := inferInstance
      rwa [Nat.zero_add] at h0
    exact ⟨U, d, hy, hd, SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension
      (n := b + d) (m := a) (pullback.snd U.ι f ≫ f ≫ g) z⟩
  constructor
  · refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq g _ fun y => ?_
    obtain ⟨U, d, hy, hd, h⟩ := atPoint y
    have sub : a - b = d := by omega
    rw [sub]
    exact fiberDimensionAt_eq_of_smoothOfRelativeDimension_ι (n := d) g (U := U) ⟨y, hy⟩
  · obtain ⟨_, d, _, _, h⟩ := atPoint (f (Classical.choice inferInstance))
    omega

/-- A smooth family over a DVR has its generic relative dimension everywhere. -/
theorem smoothOfRelativeDimension_of_smooth_of_genericFibre
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] (d : ℕ)
    [SmoothOfRelativeDimension d (pullback.snd f (specGenericFibreInclusion R K))] :
    SmoothOfRelativeDimension d f := by
  let i := specGenericFibreInclusion R K
  have : IsDominant i := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (algebraMap R K))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)]
    exact bot_le
  have : IsDominant (pullback.fst f i) := isDominant_pullback_fst_of_isOpenMap f i f.isOpenMap
  exact dimension_of_dense_pullback (IsPullback.of_hasPullback f i) d

/-- Over a field smooth descent along the given map supplies smoothness of the target. -/
theorem SmoothOfRelativeDimension.of_comp_of_surjective_of_field
    {k : Type u} [Field k] {G Q : Scheme.{u}} [Nonempty G]
    (fQ : Q ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q)
    (g h : ℕ) [SmoothOfRelativeDimension g (q ≫ fQ)] [SmoothOfRelativeDimension h q] [Surjective q]
    [QuasiCompact q] : SmoothOfRelativeDimension (g - h) fQ ∧ h ≤ g := by
  let sq := SmoothOfRelativeDimension.smooth h q
  let total := SmoothOfRelativeDimension.smooth g (q ≫ fQ)
  exact @SmoothOfRelativeDimension.of_comp_of_smoothOfRelativeDimension_of_surjective
    G Q _ inferInstance q fQ g h inferInstance inferInstance inferInstance
    (Stacks.Smooth.smooth_of_comp_surjective_smooth q fQ)

end AlgebraicGeometry
