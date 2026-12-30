/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IEqZeroSchemeIdealNeZero
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIsoInvModuleZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorEulerCharTensorLineBundleEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Mathlib.Util.WithWeakNamespace

/-! # Euler characteristic determines the length of a zero scheme -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Stacks.Morphisms

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Compute the degree on the actual curve, including when it is already a fibre. -/
theorem zeroRankOfEuler {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    [IrreducibleSpace ↥X] {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0) (V : X.TwoAffineOpenCover) (d : ℕ)
    (degree : (Module.finrank k (V.sectionsOf p M).H0 : ℤ) - Module.finrank k
      (V.sectionsOf p M).H1 =
      (Module.finrank k (V.sectionsOf p (𝟙_ X.Modules)).H0 : ℤ) -
        Module.finrank k (V.sectionsOf p (𝟙_ X.Modules)).H1 + d) :
    (Scheme.Modules.zeroSchemeIdeal s).IsInvertible ∧
      IsFiniteLocallyFreeOfRank ((Scheme.Modules.zeroSchemeIdeal s).subschemeι ≫ p) d := by
  let Z := Scheme.Modules.zeroSchemeIdeal s
  let q := Z.subschemeι ≫ p
  obtain ⟨r, rank⟩ := existsRankOfSection p hM s hs
  have free : IsFiniteLocallyFree q := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q r
  obtain ⟨fin, flat, _⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation q).mp free
  have inv : Z.IsInvertible := by
    apply Scheme.IdealSheafData.IsEffectiveCartier.isInvertible
    intro x
    obtain ⟨V, hx, f, hf, eq⟩ := Stacks.CartierAffineLocal.exists_affineOpen_isRegular Z
      (isRelativeEffectiveCartierDivisor_of_isFiniteLocallyFree p Z).1 x
    exact ⟨V, hx, f, hf, eq⟩
  obtain ⟨e, _⟩ := hM.exists_iso_invModule_zeroSchemeIdeal s inv
  have congr := V.eulerChar_sectionsOf_congr p ((λ_ Z.invModule) ≪≫ e.symm)
  have length := Scheme.IdealSheafData.IsInvertible.eulerChar_sectionsOf_tensor_invModule_eq
    p inv fin ((isFiniteLocallyFreeOfRank_iff_forall_finrank_eq q r).mp rank)
    (𝟙_ X.Modules) (Scheme.Modules.IsInvertible.unit _) V
  have eq : (r : ℤ) = d := add_left_cancel (length.symm.trans (congr.trans degree))
  exact ⟨inv, (Nat.cast_injective eq : r = d) ▸ rank⟩

theorem exists_I_eq_zeroSchemeIdeal_of_eulerChar_eq
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
      [GeometricallyIrreducible f]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ S)
    {M : (pullback f x).Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ (pullback f x).Modules ⟶ M) (hs : s ≠ 0)
    (𝒱 : (pullback f x).TwoAffineOpenCover) (d : ℕ)
    (hχ : (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) M).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) M).H1
      = (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (𝟙_ (pullback f x).Modules)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (𝟙_ (pullback f x).Modules)).H1 + d) :
    ∃ D : RelEffCartierDiv f d x, D.I = Scheme.Modules.zeroSchemeIdeal s ∧
      ∃ e : M ≅ D.lineBundle, s ≫ e.hom = D.I.invModuleSection := by
  have : SmoothOfRelativeDimension 1 (pullback.snd f x) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange 1
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun {X Y : Scheme.{u}} (p : X ⟶ Y) => SmoothOfRelativeDimension 1 p)
      (IsPullback.of_hasPullback f x) inferInstance
  have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) x
    (pullback.fst f x) (pullback.snd f x) (IsPullback.of_hasPullback f x)
  obtain ⟨inv, rank⟩ := zeroRankOfEuler (pullback.snd f x) hM s hs 𝒱 d hχ
  exact ⟨ofFiniteLocallyFreeOfRank f x (Scheme.Modules.zeroSchemeIdeal s) d rank, rfl,
    hM.exists_iso_invModule_zeroSchemeIdeal s inv⟩

end AlgebraicGeometry.RelEffCartierDiv
