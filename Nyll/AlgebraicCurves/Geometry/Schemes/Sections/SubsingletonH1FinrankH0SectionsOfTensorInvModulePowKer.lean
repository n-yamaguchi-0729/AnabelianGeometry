/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceEulerCharSectionsOfTensorEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InvertibleIdealEulerCharSectionsOfTensorInvModuleEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFiniteFinrankSubschemeIotaKerPow
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.ModulesInvertibleSubsingletonH1SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH1SectionsOfUnitEqFinrankH0EqOne
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow

/-! # Riemann–Roch for a twist by a finite Cartier divisor -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicCurve

universe u

namespace AlgebraicGeometry

open RelPicard

/-- Algebraic triviality identifies the Euler characteristic before twisting.
The contribution of a finite effective divisor then depends only on its length. -/
theorem RelPicard.IsAlgEquivZero.finite_twist
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x] (V : X.TwoAffineOpenCover)
    {L : X.Modules} (line : Scheme.Modules.IsInvertible L) (trivial : IsAlgEquivZero x L)
    {I : X.IdealSheafData} (cartier : I.IsInvertible) (finite : IsFinite (I.subschemeι ≫ x))
    {g r : ℕ} (degree : ∀ t, (I.subschemeι ≫ x).finrank t = r)
    (genus : Module.finrank K (V.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1 =
      g)
    (constants : Module.finrank K (V.sectionsOf x
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H0 = 1)
    (large : 2 * g ≤ r + 1) :
    Subsingleton (V.sectionsOf x (L ⊗ I.invModule)).H1 ∧
      Module.finrank K (V.sectionsOf x (L ⊗ I.invModule)).H0 = r + 1 - g := by
  have comparison := IsAlgEquivZero.eulerChar_sectionsOf_tensor_eq x V L
    (SheafOfModules.unit X.ringCatSheaf : X.Modules)
    line (Scheme.Modules.IsInvertible.unit X) trivial
  obtain ⟨⟨h0⟩, ⟨h1⟩⟩ := Scheme.TwoAffineOpenCover.sectionsOf_linearEquiv_of_moduleIso x V
    (show L ⊗ (SheafOfModules.unit X.ringCatSheaf : X.Modules) ≅ L from ρ_ L)
  rw [h0.finrank_eq, h1.finrank_eq] at comparison
  have increment := Scheme.IdealSheafData.IsInvertible.eulerChar_sectionsOf_tensor_invModule_eq
    x cartier finite degree L line V
  rw [comparison, genus, constants] at increment
  have vanishing := Scheme.Modules.IsInvertible.subsingleton_H1_sectionsOf_of_le_eulerChar_sub
    K x _ (line.tensor cartier.isInvertible_invModule) V (by
      rw [increment, genus, constants]
      omega)
  refine ⟨vanishing, ?_⟩
  have zero : Module.finrank K (V.sectionsOf x (L ⊗ I.invModule)).H1 = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [zero] at increment
  omega

/-- Apply the length formula to the infinitesimal neighbourhood of a section. -/
theorem subsingleton_H1_and_finrank_H0_sectionsOf_tensor_invModule_pow_ker_of_isAlgEquivZero
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (g : ℕ)
    (hg : ∀ (L : Type u) [Field L] [Algebra K L] (M : CurveModel K L) (e : M.C ≅ X)
      (_ : e.hom ≫ x = M.toBase) (Kc : Divisor K L) (g' : ℕ),
      (∀ D : Divisor K L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (p : Spec (CommRingCat.of K) ⟶ X) (hp : p ≫ x = 𝟙 _)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (h0 : IsAlgEquivZero x L)
    (r : ℕ) (hr : 2 * g ≤ r + 1) (𝒱 : X.TwoAffineOpenCover) :
    Subsingleton (𝒱.sectionsOf x (L ⊗ ((p.ker) ^ r).invModule)).H1 ∧
      Module.finrank K (𝒱.sectionsOf x (L ⊗ ((p.ker) ^ r).invModule)).H0 = r + 1 - g := by
  obtain ⟨genus, constants⟩ :=
    Scheme.TwoAffineOpenCover.finrank_H1_sectionsOf_unit_eq_and_finrank_H0_eq_one K x g hg 𝒱
  obtain ⟨finite, degree, _⟩ :=
    Scheme.Hom.isFinite_and_finrank_subschemeIota_ker_pow_of_comp_eq_id p hp r
  exact IsAlgEquivZero.finite_twist x 𝒱 hL h0
    ((Scheme.Hom.isInvertible_ker_of_comp_eq_id p hp).pow r) finite degree genus constants hr

end AlgebraicGeometry
