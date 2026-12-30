/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.OpensFlatMorphismRestrictFinrankEqMem

import StacksFrontier.RingTheory.DedekindDomain.TFAE

/-! # Finite degree over a normal curve -/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

theorem flat_and_finrank_eq_of_isFinite_of_surjective_of_ringKrullDim_le_one
    {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y]
      [IsLocallyNoetherian Y]
    (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hdim : ∀ y : Y, ringKrullDim (Y.presheaf.stalk y) ≤ 1)
    (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U] (d : ℕ)
    (hd : let : Algebra Γ(Y, U) Γ(X, π ⁻¹ᵁ U) := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
      Module.finrank Y.functionField (Y.functionField ⊗[Γ(Y, U)] Γ(X, π ⁻¹ᵁ U)) = d) :
    ∃ (_ : LocallyOfFinitePresentation π), Flat π ∧ ∀ y : Y, π.finrank y = d := by
  have : Flat π := by
    apply Flat.of_stalkMap
    intro x
    have : IsDedekindDomain (Y.presheaf.stalk (π x)) :=
      Stacks.isDedekindDomain_iff_isIntegrallyClosed_ringKrullDim_le_one.mpr
        ⟨inferInstance, hY _, hdim _⟩
    exact flat_stalkMap_of_dedekind π x
  refine ⟨inferInstance, inferInstance, fun y => ?_⟩
  let A := Γ(Y, U)
  let B := Γ(X, π ⁻¹ᵁ U)
  let a := π.appLE U (π ⁻¹ᵁ U) le_rfl
  let : Algebra A B := a.hom.toAlgebra
  have : Module.Finite A B := by
    have finite := IsFinite.finite_app π U hU
    rw [Scheme.Hom.app_eq_appLE] at finite
    exact finite
  have : Module.Flat A B := π.flat_appLE hU (hU.preimage π) le_rfl
  let v := IsLocalRing.closedPoint Y.functionField
  let w := PrimeSpectrum.comap (algebraMap A Y.functionField) v
  have dim : Module.rankAtStalk (R := A) B w = d := by
    have e := Module.rankAtStalk_baseChange (R := A) (M := B) (S := Y.functionField) v
    rw [Module.rankAtStalk_eq_finrank_of_free] at e
    exact e.symm.trans hd
  have cart : IsPullback (hU.preimage π).fromSpec (Spec.map a) π hU.fromSpec := by
    apply IsPullback.flip
    exact IsOpenImmersion.isPullback _ _ _ _
      (IsAffineOpen.SpecMap_appLE_fromSpec π hU (hU.preimage π) le_rfl).symm
      (by rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec])
  calc
    π.finrank y = π.finrank (hU.fromSpec w) :=
      π.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _
    _ = (Spec.map a).finrank w := (Scheme.Hom.finrank_of_isPullback _ _ _ _ cart w).symm
    _ = d := (Scheme.Hom.finrank_SpecMap_algebraMap A B w).trans dim

end AlgebraicGeometry
