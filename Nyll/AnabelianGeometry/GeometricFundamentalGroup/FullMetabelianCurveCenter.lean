/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameMixedCenterCharZero
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ArithmeticMetabelianKernel
public import Nyll.ProCGroups.Abelian.SigmaExactSequence

/-! # The full metabelian center of a punctured curve in characteristic zero -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian.MixedAbelianProSigma ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

/-- The full geometric metabelian group of a punctured hyperbolic curve
is center-free. The mixed quotient at all primes is the actual full
metabelian quotient. -/
theorem open_curve_fullMetabelian_centerFree_charZero
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hb : (M.openBoundaryPlaces j).Nonempty)
    (hh : 0 < 2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    Subgroup.center (MaxSolvQuot π₁ᵉᵗ(x) 2) = ⊥ := by
  let G := π₁ᵗ(M.toBase, j, x)
  have hc : Subgroup.center (Quotient (G := G) Set.univ) = ⊥ :=
    (open_tame_curve_mixedSigma_torsionFree_centerFree_charZero M j hb hh Set.univ
      ⟨2, Nat.prime_two, Set.mem_univ _, isUnit_iff_ne_zero.mpr (by norm_num)⟩ x).2
  let W : MaxSolvQuot G 2 ≃* Quotient (G := G) Set.univ :=
    QuotientGroup.quotientMulEquivOfEq (kernel_univ_eq_secondDerived (G := G)).symm
  let E := (topMaxSolvQuotCongr (tameProjectionEquivOfCharZero M.toBase j x) 2).toMulEquiv
  let e := E.trans W
  have hMap : (Subgroup.center (MaxSolvQuot π₁ᵉᵗ(x) 2)).map e.toMonoidHom = ⊥ :=
    (Subgroup.map_center_eq e).trans hc
  exact Subgroup.map_injective e.injective (hMap.trans (Subgroup.map_bot _).symm)

end AnabelianGeometry
