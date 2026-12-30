/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.RingTheory.FinitePresentation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleGenericPointNotMemSupportZeroSchemeIdeal
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IEqProper

/-! # Nonzero sections on smooth proper geometric curves -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- The zero locus of a nonzero section on a smooth proper irreducible curve is finite flat. -/
theorem existsRankOfSection {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    [IrreducibleSpace ↥X] {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0) :
    ∃ r, Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.zeroSchemeIdeal s).subschemeι ≫ p) r := by
  apply existsRankOfSupportFinite
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have := isReduced_of_smooth_of_isAffine p
  have := isIntegral_of_irreducibleSpace_of_isReduced X
  have nonempty : ((Scheme.Modules.zeroSchemeIdeal s).support.compl : Set X).Nonempty :=
    ⟨genericPoint _, hM.genericPoint_notMem_support_zeroSchemeIdeal s hs⟩
  exact (AlgebraicCurve.finite_compl_of_isOpen p _ nonempty).subset (fun _ hz h => h hz)

theorem exists_I_eq_zeroSchemeIdeal_of_ne_zero_of_isProper
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
      [GeometricallyIrreducible f]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ S)
    {M : (pullback f x).Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ (pullback f x).Modules ⟶ M) (hs : s ≠ 0) :
    ∃ (r : ℕ) (D : RelEffCartierDiv f r x), D.I = Scheme.Modules.zeroSchemeIdeal s := by
  have : SmoothOfRelativeDimension 1 (pullback.snd f x) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange 1
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun {X Y : Scheme.{u}} (p : X ⟶ Y) => SmoothOfRelativeDimension 1 p)
      (IsPullback.of_hasPullback f x) inferInstance
  have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) x
    (pullback.fst f x) (pullback.snd f x) (IsPullback.of_hasPullback f x)
  obtain ⟨r, rank⟩ := existsRankOfSection (pullback.snd f x) hM s hs
  exact ⟨r, ofFiniteLocallyFreeOfRank f x (Scheme.Modules.zeroSchemeIdeal s) r rank, rfl⟩

end AlgebraicGeometry.RelEffCartierDiv
