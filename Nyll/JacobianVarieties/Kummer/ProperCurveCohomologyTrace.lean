/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Kummer.FiniteAdicH1
public import Nyll.EtaleCohomology.Classical.AdicCupPullback
public import Nyll.JacobianVarieties.Kummer.CurveGraphCycleDegree
public import Nyll.JacobianVarieties.Kummer.CurveNativeCupDuality
public import Nyll.JacobianVarieties.Kummer.FiniteH1Cardinality

/-!
# Traces of endomorphisms acting trivially on H¹ of a proper curve

The finite Kummer cardinality formula determines the rank of the Tate module
and hence of rational H¹. In positive genus the perfect cup pairing produces
a nonzero class in H² fixed by the endomorphism. Its normalization computes
the trace on H².
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open EtaleCohomology.Classical
open JacobianVarieties.Picard.Proofs.Pic0PointsAbelJacobi.AlgebraicGeometry.RelPicard

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] (M : CurveModel K F)
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

include hℓ

/-- The dimension of rational étale H¹ is twice the function-field genus. -/
theorem finrank_rationalEllAdicH1_eq_two_mul_genusFF :
    Module.finrank ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 1) = 2 * genusFF K F := by
  have : Algebra.EssFiniteType K F := DictGlue.essFiniteType_of_curveModel M
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  obtain ⟨ε⟩ := M.nonempty_rationalPoint
  have hcard (n : ℕ) :
      Nat.card (Submodule.torsionBy ℤ (Pic0 K F) ((ℓ ^ n : ℕ) : ℤ)) =
        (ℓ ^ n) ^ (2 * genusFF K F) := by
    let m : ℕ+ := ⟨ℓ ^ n, pow_pos (Fact.out : ℓ.Prime).pos n⟩
    have hm : IsUnit ((m : ℕ) : K) := by
      change IsUnit ((ℓ ^ n : ℕ) : K)
      rw [Nat.cast_pow]
      exact hℓ.pow n
    exact (Nat.card_congr (M.kummerTorsionCohomologyEquiv m hm ε.val).toEquiv).trans
      (M.natCard_finiteH1_eq_pow_genus_of_isUnit ε m hm ε.val)
  obtain ⟨⟨basis⟩, _⟩ :=
    TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow
      ℓ (Pic0 K F) (2 * genusFF K F) hcard
  let b := basis.map (M.kummerTateEllAdicH1Equiv ε.val ℓ hℓ)
  exact (Module.finrank_eq_card_basis (b.baseChange ℚ_[ℓ])).trans (Fintype.card_fin _)

/-- On a positive-genus curve the identity action on H¹ forces trace one on H². -/
theorem rationalH2_trace_eq_one_of_rationalH1Pullback_eq_one
    (hg : 0 < genusFF K F) (v : M.C ⟶ M.C)
    (hv : rationalEllAdicCohomologyPullback ℓ v 1 = 1) :
    LinearMap.trace ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 2)
      (rationalEllAdicCohomologyPullback ℓ v 2) = 1 := by
  have : FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 1) :=
    M.finiteDimensional_rationalEllAdicH1 ℓ hℓ
  have hpos : 0 < Module.finrank ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 1) := by
    rw [M.finrank_rationalEllAdicH1_eq_two_mul_genusFF ℓ hℓ]
    exact Nat.mul_pos (by decide) hg
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨y, hy⟩ : ∃ y, M.nativeRationalEllAdicCupPairing ℓ hℓ 1 1 rfl x y ≠ 0 := by
    by_contra h
    apply hx
    apply (M.nativeRationalEllAdicCupPairing_one_one_nondegenerate ℓ hℓ).1 x
    intro y
    exact not_ne_iff.mp fun hne => h ⟨y, hne⟩
  let z := rationalEllAdicCup M.C ℓ 1 1 2 rfl x y
  let e := M.nativeRationalEllAdicH2DegreeEquiv ℓ hℓ
  have hz : rationalEllAdicCohomologyPullback ℓ v 2 z = z := by
    have hc := rationalEllAdicCohomologyPullback_cup ℓ v 1 1 2 rfl x y
    rw [hv] at hc
    exact hc
  have he : e z ≠ 0 := hy
  have hs : e.symm 1 = (e z)⁻¹ • z := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ he]
  rw [M.nativeRationalEllAdicH2_trace ℓ hℓ]
  change e (rationalEllAdicCohomologyPullback ℓ v 2 (e.symm 1)) = 1
  rw [hs, map_smul, hz, ← hs, LinearEquiv.apply_symm_apply]

end AlgebraicCurve.CurveModel
