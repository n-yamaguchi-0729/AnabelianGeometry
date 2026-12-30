/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorEulerCharTensorLineBundleEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.ProjSpacePolynomialNatDegreeLeEulerCharTwistStdCoverPullbackEq
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Tensor product degrees from the second difference of the Euler polynomial -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open AlgebraicGeometry.Scheme.Modules OModulePresheaf

variable {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (.of K))
    (V : X.TwoAffineOpenCover)

variable [IsProper x] [SmoothOfRelativeDimension 1 x]

theorem eulerNumber_square_twist {M L : X.Modules}
    (hM : Modules.IsInvertible M) (hL : Modules.IsInvertible L) :
    V.eulerNumber x (M ⊗ L ⊗ L) = 2 * V.eulerNumber x (M ⊗ L) - V.eulerNumber x M := by
  obtain ⟨p, bound, eval⟩ := exists_polynomial_forall_eulerChar_tensor_tensorPow_eq
    x V.toOrderedAffineCover M
    (isCoherent_ofModules_of_locallyTrivial x M hM.exists_trivialization)
    (isQuasicoherent_ofModules_of_locallyTrivial x M hM.exists_trivialization)
    ⊤ (supportedIn_univ _) 1
    ((topologicalKrullDim_subspace_le X _).trans
      (SmoothOfRelativeDimension.topologicalKrullDim_le x 1))
    L hL.exists_trivialization
  obtain ⟨a, b, hp⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one bound
  have affine (n : ℕ) :
      (V.eulerNumber x (M ⊗ L.tensorPow n) : ℚ) = a * n + b := by
    rw [← V.ordered_eulerNumber x, eval n, hp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
  have h0 := affine 0
  have h1 := affine 1
  have h2 := affine 2
  rw [tensorPow_zero, V.eulerNumber_iso x (ρ_ M)] at h0
  erw [V.eulerNumber_iso x (whiskerLeftIso M (Stacks.TensorPowers.oneIso L L))] at h1
  erw [show (2 : ℕ) = 1 + 1 from rfl, tensorPow_succ,
    V.eulerNumber_iso x (whiskerLeftIso M
      (whiskerRightIso (Stacks.TensorPowers.oneIso L L) L))] at h2
  have eq : (V.eulerNumber x (M ⊗ L ⊗ L) : ℚ) =
      2 * (V.eulerNumber x (M ⊗ L) : ℚ) - (V.eulerNumber x M : ℚ) := by
    rw [h2, h1, h0]
    push_cast
    ring
  exact_mod_cast eq

theorem eulerNumber_square {L : X.Modules} (h : Modules.IsInvertible L) :
    V.eulerNumber x (L ⊗ L) = 2 * V.eulerNumber x L - V.eulerNumber x (𝟙_ X.Modules) := by
  have unit : Modules.IsInvertible (𝟙_ X.Modules) := IsInvertible.unit X
  have eq := V.eulerNumber_square_twist x unit h
  erw [V.eulerNumber_iso x (λ_ (L ⊗ L)), V.eulerNumber_iso x (λ_ L)] at eq
  exact eq

/-- Polarize the square formula. This works over arbitrary fields and does not require
a presentation by divisors. -/
theorem eulerNumber_tensor {L M : X.Modules} (h : Modules.IsInvertible L)
    (g : Modules.IsInvertible M) :
    V.eulerNumber x (L ⊗ M) =
      V.eulerNumber x L + V.eulerNumber x M - V.eulerNumber x (𝟙_ X.Modules) := by
  let swap : (L ⊗ M) ⊗ (L ⊗ M) ≅ (L ⊗ L) ⊗ (M ⊗ M) :=
    ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  have eq := V.eulerNumber_iso x swap
  rw [V.eulerNumber_square x (h.tensor g), V.eulerNumber_square_twist x (h.tensor h) g,
    V.eulerNumber_iso x (β_ (L ⊗ L) M), V.eulerNumber_square_twist x g h,
    V.eulerNumber_iso x (β_ M L), V.eulerNumber_square x h] at eq
  omega

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

theorem eulerChar_sectionsOf_tensor_eq_add_sub
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (L L' : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (𝒱 : X.TwoAffineOpenCover) :
    ((Module.finrank K (𝒱.sectionsOf x (L ⊗ L')).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x (L ⊗
      L')).H1)
      = ((Module.finrank K (𝒱.sectionsOf x L).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x L).H1)
        + ((Module.finrank K (𝒱.sectionsOf x L').H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x L').H1)
        - ((Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H0 :
          ℤ)
            - Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf :
              X.Modules)).H1) :=
  𝒱.eulerNumber_tensor x hL hL'

end AlgebraicGeometry.Scheme.Modules.IsInvertible
