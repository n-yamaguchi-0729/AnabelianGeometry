/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Away.FunctionFieldNormalization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionFieldAutomorphisms

/-!
# Automorphisms of finite étale covers of the punctured line

Pass from the given cover to its function field and use the actual
normalization of the polynomial ring. Neither a compactification of the
cover nor an existence theorem for analytic covers is needed.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups Polynomial

universe u

/-- All Galois covers of one punctured affine line have deck groups
whose number of generators admits a common finite bound. -/
theorem exists_generators_aut_of_puncturedLine
    {K : Type u} [Field K] [IsAlgClosed K] [Algebra K ℂ] (r : K[X]) (hr : r ≠ 0) :
    let S := Localization.Away r
    let : IsDomain S := IsLocalization.Away.isDomain S hr
    let : IsIntegrallyClosed S :=
      isIntegrallyClosed_of_isLocalization S (Submonoid.powers r)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hr))
    ∀ (Y : FiniteEtale (Spec (.of S))) [IsGalois Y],
      ∃ t : Finset (Aut Y), t.card ≤ (4 ^ (r.rootSet ℂ).ncard) ^ 2 ∧
        Subgroup.closure (t : Set (Aut Y)) = ⊤ := by
  intro S hDom hNor Y hY
  let X₀ := Spec (.of S)
  let : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
  let L := X₀.functionField
  let E := Y.left.functionField
  let : Algebra K[X] L := localizationAwaySpecFunctionFieldAlgebra r hr
  have : IsFractionRing K[X] L := localizationAwaySpecFunctionField_isFractionRing r hr
  let : Algebra L E := finiteEtaleFunctionFieldAlgebra Y
  let : Algebra K[X] E := finiteEtaleAwayFunctionFieldAlgebra r hr Y
  have : IsScalarTower K[X] L E := finiteEtaleAway_functionField_isScalarTower r hr Y
  have : FiniteDimensional L E := finiteDimensional_functionField_of_finiteEtale_isConnected Y
  have : _root_.IsGalois L E := isGalois_functionField_of_isGalois_finiteEtale Y hY
  exact exists_generators_of_op_equiv (finiteEtaleAutOpFunctionFieldMulEquiv Y hY)
    (exists_generators_of_etale_functionField (L := L) (E := E) r hr
      (localization_away_integralClosure_functionField_etale_of_finiteEtale r hr Y))

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
