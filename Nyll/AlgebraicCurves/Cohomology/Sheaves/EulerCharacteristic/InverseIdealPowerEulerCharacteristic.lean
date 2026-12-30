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
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InvertibleIdealEulerCharSectionsOfTensorInvModuleEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorEulerCharTensorLineBundleEq

/-! # Degree rules for pullbacks of invertible ideals -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace AlgebraicGeometry

namespace Scheme.IdealSheafData

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (ι : Y ⟶ X)
  (y : Y ⟶ Spec (.of k)) (V : Y.TwoAffineOpenCover)

/-- The change of the Euler number on the fibre for all line bundle twists. -/
structure HasEulerDegree (I : X.IdealSheafData) (d : ℤ) : Prop where
  /-- The ideal defines an invertible sheaf. -/
  invertible : I.IsInvertible
  /-- Twisting by its inverse increases the fibre Euler characteristic by the degree. -/
  twist : ∀ {M : X.Modules}, Modules.IsInvertible M →
    V.eulerNumber y ((Modules.pullback ι).obj (I.invModule ⊗ M)) =
      V.eulerNumber y ((Modules.pullback ι).obj M) + d

theorem IsInvertible.hasEulerDegree [IsProper y] {I : X.IdealSheafData}
    (hI : I.IsInvertible) (hJ : (I.comap ι).IsInvertible) {d : ℕ}
    (fin : IsFinite ((I.comap ι).subschemeι ≫ y))
    (rank : ∀ q : Spec (.of k), ((I.comap ι).subschemeι ≫ y).finrank q = d) :
    HasEulerDegree ι y V I d := by
  obtain ⟨e⟩ := hI.nonempty_pullback_invModule_iso ι hJ
  refine ⟨hI, fun {M} hM => ?_⟩
  exact V.eulerNumber_of_inverse_ideal y hJ fin rank (hM.pullback ι)
    (Modules.pullbackTensorObjIso ι _ _ ≪≫ β_ _ _ ≪≫ whiskerLeftIso _ e)

namespace HasEulerDegree

theorem one : HasEulerDegree ι y V (1 : X.IdealSheafData) 0 := by
  let J : X.IdealSheafData := 1
  have hJ : J.IsInvertible := by
    change (1 : X.IdealSheafData).IsInvertible
    rw [one_eq_top]
    exact isInvertible_top
  obtain ⟨e⟩ := hJ.nonempty_mul_invModule_iso_tensor hJ
  have pair : J.module ⊗ J.invModule ≅ 𝟙_ X.Modules := hJ.isInvertible_module.dual.2.some
  have join : J.invModule ⊗ J.invModule ≅ J.invModule :=
    e.symm ≪≫ eqToIso (congrArg invModule (one_mul J))
  have unit : J.invModule ≅ 𝟙_ X.Modules :=
    (λ_ _).symm ≪≫ whiskerRightIso pair.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ join ≪≫ pair
  refine ⟨hJ, fun {M} _ => ?_⟩
  rw [add_zero]
  exact V.eulerNumber_iso y ((Modules.pullback ι).mapIso (whiskerRightIso unit M ≪≫ λ_ M))

variable {ι y V} {I J : X.IdealSheafData} {a b : ℤ}

theorem mul (p : HasEulerDegree ι y V I a) (q : HasEulerDegree ι y V J b) :
    HasEulerDegree ι y V (I * J) (a + b) := by
  obtain ⟨e⟩ := p.invertible.nonempty_mul_invModule_iso_tensor q.invertible
  refine ⟨p.invertible.mul q.invertible, fun {M} hM => ?_⟩
  rw [V.eulerNumber_iso y ((Modules.pullback ι).mapIso (whiskerRightIso e M ≪≫ α_ _ _ _)),
    p.twist (q.invertible.isInvertible_invModule.tensor hM), q.twist hM, add_assoc, add_comm b a]

theorem pow (p : HasEulerDegree ι y V I a) (n : ℕ) :
    HasEulerDegree ι y V (I ^ n) (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one ι y V
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul p

theorem untwist (p : HasEulerDegree ι y V I a) {M : X.Modules} (hM : Modules.IsInvertible M) :
    V.eulerNumber y ((Modules.pullback ι).obj (I.module ⊗ M)) =
      V.eulerNumber y ((Modules.pullback ι).obj M) - a := by
  have pair : I.module ⊗ I.invModule ≅ 𝟙_ X.Modules :=
    p.invertible.isInvertible_module.dual.2.some
  have cancel : I.invModule ⊗ I.module ⊗ M ≅ M :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _ ≪≫ pair) _ ≪≫ λ_ M
  exact eq_sub_iff_add_eq.mpr
    ((p.twist (p.invertible.isInvertible_module.tensor hM)).symm.trans
      (V.eulerNumber_iso y ((Modules.pullback ι).mapIso cancel)))

end HasEulerDegree

end Scheme.IdealSheafData

namespace Scheme.IdealSheafData.IsInvertible

theorem eulerChar_sectionsOf_pullback_pow_invModule_tensor_eq_add_mul
    {k : Type u} [Field k] {X Y : Scheme.{u}} (ι : Y ⟶ X) (y : Y ⟶ Spec (CommRingCat.of k))
      [IsProper y]
    {I : X.IdealSheafData} (hI : I.IsInvertible) (hIY : (I.comap ι).IsInvertible) {d : ℕ}
    (hZ : IsFinite ((I.comap ι).subschemeι ≫ y))
    (hdeg : ∀ t : Spec (CommRingCat.of k), ((I.comap ι).subschemeι ≫ y).finrank t = d)
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (r : ℕ) (𝒲 : Y.TwoAffineOpenCover) :
    (Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj ((I ^ r).invModule ⊗ M))).H0
      : ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj ((I ^ r).invModule ⊗
          M))).H1
      = (Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj M)).H0 : ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj M)).H1 + r * d := by
  exact ((hI.hasEulerDegree ι y 𝒲 hIY hZ hdeg).pow r).twist hM

end Scheme.IdealSheafData.IsInvertible

end AlgebraicGeometry
