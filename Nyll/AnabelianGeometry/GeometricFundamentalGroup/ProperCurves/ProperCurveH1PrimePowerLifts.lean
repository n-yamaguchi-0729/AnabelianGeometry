/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.ProperH1PrimePowerLifts
public import Nyll.EtaleFundamentalGroups.Cohomology.AffineGeometricH1Lifts
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveTwoAffineCoverMem
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks

/-!
# Characteristic-primary H¹ lifts on the original proper curve model

The actual curve supplies a two-affine cover and normality. The empty-chart
edge case is affine and is handled directly by the old affine Witt
classification. Otherwise both chart opens are nonempty and the proved
proper gluing construction applies.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory
open EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The actual proper curve's cyclic H¹ classes lift one step in the
characteristic prime, with no ordinary or p-rank assumption. -/
theorem proper_curve_primePowerH1_reduction_surjective (n : ℕ) :
    Function.Surjective (Sheaf.H.map
      ((constantSheaf M.C.smallEtaleTopology AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom
          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom)) 1) := by
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  let P : M.C := Classical.choice inferInstance
  obtain ⟨𝒱, hP⟩ := SmoothProperCurve.exists_twoAffineOpenCover_mem_of_isAlgClosed K M.toBase P
  have : Nonempty 𝒱.U0 := ⟨⟨P, hP⟩⟩
  by_cases h₁ : Nonempty 𝒱.U1
  · let := h₁
    exact Scheme.TwoAffineOpenCover.primePowerH1_reduction_surjective p 𝒱 M.toBase n
  · have hU₁ : 𝒱.U1 = ⊥ := by
      apply bot_unique
      intro x hx
      exact False.elim (h₁ ⟨⟨x, hx⟩⟩)
    have hU₀ : 𝒱.U0 = ⊤ := by simpa only [hU₁, sup_bot_eq] using 𝒱.sup_eq_top
    have : IsAffine (⊤ : M.C.Opens).toScheme := hU₀ ▸ 𝒱.isAffineOpen_U0
    have : IsAffine M.C := IsAffine.of_isIso M.C.topIso.inv
    exact affine_primePowerH1_reduction_surjective p M.C M.toBase n

end AnabelianGeometry
