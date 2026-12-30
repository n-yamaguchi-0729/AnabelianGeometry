/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.IdealProductEulerCharacteristic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFiniteFinrankSubschemeIotaKerPow
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivH1SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH0UnitFibreEqOne
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.BijectiveAlgebraMapAppTop

/-! # Euler numbers of signed sums of rational points -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

namespace IdealSheafData

variable {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (.of K))
  (V : X.TwoAffineOpenCover)

/-- A rational point on a smooth relative curve has Euler degree one. -/
theorem HasEulerDegree.point [IsProper x] [SmoothOfRelativeDimension 1 x]
    (p : Spec (.of K) ⟶ X) (hp : p ≫ x = 𝟙 _) :
    HasEulerDegree (𝟙 X) x V p.ker 1 := by
  have inv := Hom.isInvertible_ker_of_comp_eq_id p hp
  obtain ⟨fin, rank, _⟩ := Hom.isFinite_and_finrank_subschemeIota_ker_pow_of_comp_eq_id p hp 1
  rw [pow_one] at fin rank
  refine ⟨inv, fun {M} hM => ?_⟩
  have e := V.eulerNumber_of_inverse_ideal x inv fin rank hM
    ((Modules.pullbackId X).app (p.ker.invModule ⊗ M) ≪≫ β_ _ _)
  rw [V.eulerNumber_iso x ((Modules.pullbackId X).app M)]
  rw [Nat.cast_one] at e
  exact e

variable {x V}

/-- Subtracting a second divisor uses the negative degree of its ideal. -/
theorem HasEulerDegree.difference {I J : X.IdealSheafData} {a b : ℤ}
    (pos : HasEulerDegree (𝟙 X) x V I a) (neg : HasEulerDegree (𝟙 X) x V J b) :
    V.eulerNumber x (I.invModule ⊗ J.module) = V.eulerNumber x (𝟙_ X.Modules) + a - b := by
  have unit : Modules.IsInvertible (𝟙_ X.Modules) := Modules.IsInvertible.unit X
  have add := pos.twist neg.invertible.isInvertible_module
  have sub := neg.untwist unit
  rw [V.eulerNumber_iso x ((Modules.pullbackId X).app (I.invModule ⊗ J.module)),
    V.eulerNumber_iso x ((Modules.pullbackId X).app J.module)] at add
  rw [V.eulerNumber_iso x ((Modules.pullbackId X).app (J.module ⊗ 𝟙_ X.Modules) ≪≫ ρ_ J.module),
    V.eulerNumber_iso x ((Modules.pullbackId X).app (𝟙_ X.Modules))] at sub
  erw [add, sub, sub_add_eq_add_sub]
  rfl

end IdealSheafData

namespace TwoAffineOpenCover

theorem eulerChar_sectionsOf_invModule_pow_ker_tensor_module_prod_ker_eq
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (g : ℕ) (𝒱₀ : X.TwoAffineOpenCover)
    (hg : Module.finrank K (𝒱₀.sectionsOf x (𝟙_ X.Modules)).H1 = g)
    (p : Spec (CommRingCat.of K) ⟶ X) (hp : p ≫ x = 𝟙 _) (r : ℕ)
    {n : ℕ} (v : Fin n → {q : Spec (CommRingCat.of K) ⟶ X // q ≫ x = 𝟙 _})
    (𝒱 : X.TwoAffineOpenCover) :
    (Module.finrank K (𝒱.sectionsOf x (((p.ker) ^ r).invModule ⊗ (∏ j, (v j).val.ker).module)).H0 :
      ℤ) -
        Module.finrank K (𝒱.sectionsOf x (((p.ker) ^ r).invModule ⊗ (∏ j,
          (v j).val.ker).module)).H1 =
      1 - g + r - n := by
  have pos := (IdealSheafData.HasEulerDegree.point x 𝒱 p hp).pow r
  have neg := IdealSheafData.HasEulerDegree.prod Finset.univ (fun j => (v j).val.ker)
    (fun _ => (1 : ℤ)) (fun j _ => IdealSheafData.HasEulerDegree.point x 𝒱 (v j).val (v j).property)
  have unit : Modules.IsInvertible (𝟙_ X.Modules) := Modules.IsInvertible.unit X
  obtain ⟨e⟩ := nonempty_linearEquiv_H1_sectionsOf_of_isSeparated x (𝟙_ X.Modules)
    unit.exists_trivialization 𝒱 𝒱₀
  have h₀ : Module.finrank K (𝒱.sectionsOf x (𝟙_ X.Modules)).H0 = 1 :=
    𝒱.finrank_unit_of_bijective x (bijective_algebraMap_appTop_of_isProper_of_isIntegral K x)
  have base : 𝒱.eulerNumber x (𝟙_ X.Modules) = 1 - g := by
    rw [eulerNumber, h₀, Nat.cast_one, e.finrank_eq, hg]
  have result := pos.difference neg
  rw [base, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at result
  exact result

end TwoAffineOpenCover

end AlgebraicGeometry.Scheme
