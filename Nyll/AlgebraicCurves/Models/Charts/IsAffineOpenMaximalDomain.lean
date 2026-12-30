/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.OpensProperToSpecPolynomial
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.ValuationRingStalkSmoothOfRelativeDimensionOne
import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.OpensFinitePreimageSingletonToSpecPolynomial
import StacksFrontier.AlgebraicGeometry.CurveFiniteMorphism.Basic

/-! # Affineness via dominance of the polynomial coordinate -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Polynomial

universe u

namespace AlgebraicCurve

private theorem affine_of_proper_coordinate {k : Type u} [Field k]
    {Y : Scheme.{u}} [IrreducibleSpace Y] [TopologicalSpace.NoetherianSpace Y]
    (dim : topologicalKrullDim Y ≤ 1)
    (a : k[X] →+* Γ(Y, ⊤)) (inj : Function.Injective a)
    (proper : IsProper (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom a))) : IsAffine Y := by
  let π := Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom a)
  have : IsDominant π := dominant_of_coordinate_injective a inj
  have : Surjective π := Surjective.of_universallyClosed_of_isDominant π
  obtain ⟨m, hm⟩ := Ideal.exists_maximal k[X]
  obtain ⟨x, hx⟩ := π.surjective ⟨m, hm.isPrime⟩
  obtain ⟨y, hy⟩ := π.surjective ⟨⊥, Ideal.isPrime_bot⟩
  have : IsFinite π := isFinite_of_isProper_of_exists_apply_ne π dim ⟨x, y, fun h => by
    have eq : m = ⊥ := congrArg PrimeSpectrum.asIdeal (hx.symm.trans (h.trans hy))
    exact Polynomial.not_isField k (Ring.isField_iff_maximal_bot.mpr (eq ▸ hm))⟩
  exact isAffine_of_isAffineHom π

theorem isAffineOpen_of_maximal_domain
    {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (s : Γ(C, U))
    (hU : ∀ x : C, C.germToFunctionField U s ∈
      (algebraMap (C.presheaf.stalk x) C.functionField).range → x ∈ U)
    (hs : let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
      Transcendental k (C.germToFunctionField U s)) :
    IsAffineOpen U := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have : IsNoetherian C := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  refine affine_of_proper_coordinate (Y := U.toScheme) ?_ _ (coordinate_injective c U s hs)
    (Scheme.Opens.isProper_toSpecPolynomial_of_maximal c
      (valuationRing_stalk_of_smoothOfRelativeDimension_one c) U s hU)
  exact (Topology.IsInducing.topologicalKrullDim_le U.ι.isOpenEmbedding.isInducing).trans
    (SmoothOfRelativeDimension.topologicalKrullDim_le c 1)

end AlgebraicCurve
