/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InverseIdealPowerEulerCharacteristic
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.IdealPowerEulerCharacteristic

/-! # Products of ideals and the sum of their Euler degrees -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace AlgebraicGeometry


namespace Scheme.IdealSheafData

theorem HasEulerDegree.prod
    {k : Type u} [Field k] {X Y : Scheme.{u}} {ι : Y ⟶ X} {y : Y ⟶ Spec (.of k)}
    {V : Y.TwoAffineOpenCover} {F : Type v} (S : Finset F)
    (J : F → X.IdealSheafData) (d : F → ℤ)
    (h : ∀ i ∈ S, HasEulerDegree ι y V (J i) (d i)) :
    HasEulerDegree ι y V (∏ i ∈ S, J i) (∑ i ∈ S, d i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact HasEulerDegree.one ι y V
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Scheme.IdealSheafData

namespace Scheme.IdealSheafData.IsInvertible

theorem eulerChar_sectionsOf_pullback_finsetProd_pow_invModule_tensor_and_module_tensor
    {k : Type u} [Field k] {X Y : Scheme.{u}} (ι : Y ⟶ X) (y : Y ⟶ Spec (CommRingCat.of k))
      [IsProper y]
    {F : Type v} (S : Finset F) (I : F → X.IdealSheafData) (a d : F → ℕ)
    (hI : ∀ i ∈ S, (I i).IsInvertible) (hIY : ∀ i ∈ S, ((I i).comap ι).IsInvertible)
    (hZ : ∀ i ∈ S, IsFinite (((I i).comap ι).subschemeι ≫ y))
    (hdeg : ∀ i ∈ S, ∀ t : Spec (CommRingCat.of k), (((I i).comap ι).subschemeι ≫ y).finrank t = d
      i)
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (𝒲 : Y.TwoAffineOpenCover) :
    ((Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj ((∏ i ∈ S, I i ^ a
      i).invModule ⊗ M))).H0 : ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj ((∏ i ∈ S, I i ^ a
          i).invModule ⊗ M))).H1
      = (Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj M)).H0 : ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj M)).H1
        + ∑ i ∈ S, (a i : ℤ) * (d i : ℤ)) ∧
    ((Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj ((∏ i ∈ S, I i ^ a
      i).module ⊗ M))).H0 : ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj ((∏ i ∈ S, I i ^ a
          i).module ⊗ M))).H1
      = (Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj M)).H0 : ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj M)).H1
        - ∑ i ∈ S, (a i : ℤ) * (d i : ℤ)) := by
  have total := Scheme.IdealSheafData.HasEulerDegree.prod S
    (fun i => I i ^ a i) (fun i => (a i : ℤ) * (d i : ℤ)) fun i hi =>
      ((hI i hi).hasEulerDegree ι y 𝒲 (hIY i hi) (hZ i hi) (hdeg i hi)).pow (a i)
  exact ⟨total.twist hM, total.untwist hM⟩

end Scheme.IdealSheafData.IsInvertible

end AlgebraicGeometry
