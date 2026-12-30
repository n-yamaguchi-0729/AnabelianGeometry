/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.ShortExactKerModuleTensor
public import Nyll.SchemeTheory.HomologicalAlgebra.FiniteDimensionalExactSequences
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFiniteH0SubsingletonH1SectionsOfPushforward
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SurjectiveAppShortExact
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.SchemeTheory.Modules.Exactness
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafAffSES
public import Nyll.SchemeTheory.Modules.Sections.NativeSectionObjects
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.SheafEulerCharEqAdd
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesIso

/-! # Euler numbers for short exact sequences and finite closed subschemes -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme.Modules OModulePresheaf

namespace TwoAffineOpenCover

variable {k : Type u} [Field k] {Y : Scheme.{u}} (y : Y ⟶ Spec (.of k))
  (V : Y.TwoAffineOpenCover)

/-- Euler characteristic computed using the two given affine charts. -/
def eulerNumber (M : Y.Modules) : ℤ :=
  (Module.finrank k (V.sectionsOf y M).H0 : ℤ) - Module.finrank k (V.sectionsOf y M).H1

theorem eulerNumber_iso {M N : Y.Modules} (e : M ≅ N) :
    V.eulerNumber y M = V.eulerNumber y N :=
  V.eulerChar_sectionsOf_congr y e

variable {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (.of K))
    (W : X.TwoAffineOpenCover)

theorem ordered_eulerNumber (M : X.Modules) :
    (toOModulePresheaf x M).eulerChar W.toOrderedAffineCover = W.eulerNumber x M := by
  let F := toOModulePresheaf x M
  have card : Fintype.card W.toOrderedAffineCover.ι = 2 := by
    change Fintype.card (ULift.{u} (Fin 2)) = 2
    rw [Fintype.card_ulift, Fintype.card_fin]
  change F.eulerChar W.toOrderedAffineCover = _
  rw [eulerChar_def, card, Finset.sum_range_succ, Finset.sum_range_one, cechFinrank_zero,
    F.cechFinrank_succ W.toOrderedAffineCover 0, (F.twoChartH0Equiv W).finrank_eq,
      (F.twoChartHSuccZeroEquiv W).finrank_eq,
    pow_zero, one_mul, pow_one, neg_one_mul, ← sub_eq_add_neg]
  rfl

/-- Transport additivity to any chosen models of the three terms. -/
theorem eulerNumber_exact [IsSeparated x] {A B C : X.Modules}
    (S : ShortComplex X.Modules) (h : S.ShortExact)
    (a : S.X₁ ≅ A) (b : S.X₂ ≅ B) (c : S.X₃ ≅ C)
    [B.IsQuasicoherent] [C.IsQuasicoherent]
    (ha : (toOModulePresheaf x A).CechFinite W.toOrderedAffineCover)
    (hb : (toOModulePresheaf x B).CechFinite W.toOrderedAffineCover)
    (hc : (toOModulePresheaf x C).CechFinite W.toOrderedAffineCover) :
    W.eulerNumber x B = W.eulerNumber x A + W.eulerNumber x C := by
  let T := W.toOrderedAffineCover
  have : S.X₂.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso b.symm
      (inferInstanceAs B.IsQuasicoherent)
  have : S.X₃.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso c.symm
      (inferInstanceAs C.IsQuasicoherent)
  have finite {M N : X.Modules} (i : M ≅ N) :=
    (nonempty_cechEquiv_ofModules_of_iso x i T).2.2.mpr
  rw [← W.eulerNumber_iso x a, ← W.eulerNumber_iso x b, ← W.eulerNumber_iso x c,
    ← W.ordered_eulerNumber x, ← W.ordered_eulerNumber x, ← W.ordered_eulerNumber x]
  exact eulerChar_eq_add_of_affSES (toOModulePresheafAffSES x S h) T
    (finite a ha) (finite b hb) (finite c hc)

end TwoAffineOpenCover

namespace IdealSheafData.IsInvertible

theorem eulerChar_sectionsOf_tensor_invModule_eq
    {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) [IsProper x]
    {I : X.IdealSheafData} (hI : I.IsInvertible) {r : ℕ}
    (hZ : IsFinite (I.subschemeι ≫ x))
    (hdeg : ∀ t : Spec (CommRingCat.of k), (I.subschemeι ≫ x).finrank t = r)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (𝒱 : X.TwoAffineOpenCover) :
    (Module.finrank k (𝒱.sectionsOf x (L ⊗ I.invModule)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf x (L ⊗ I.invModule)).H1
      = (Module.finrank k (𝒱.sectionsOf x L).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf x L).H1 + r
        := by
  let F := L ⊗ I.invModule
  have inv : Modules.IsInvertible F := hL.tensor hI.isInvertible_invModule
  obtain ⟨S, exactS, ⟨left⟩, ⟨middle⟩, ⟨right⟩⟩ :=
    exists_shortExact_ker_module_tensor_of_isClosedImmersion I.subschemeι F
      ((isLocallyFreeOfRank_one_iff_isInvertible _).mpr inv)
  have ev : I.module ⊗ I.invModule ≅ 𝟙_ X.Modules := hI.isInvertible_module.dual.2.some
  have ideal : I.subschemeι.ker.module ≅ I.module := eqToIso (by rw [ker_subschemeι])
  have model : S.X₁ ≅ L :=
    left ≪≫ whiskerRightIso ideal F ≪≫ β_ _ _ ≪≫ α_ L I.invModule I.module ≪≫
      whiskerLeftIso L (β_ _ _ ≪≫ ev) ≪≫ ρ_ L
  let N := (Modules.pullback I.subschemeι).obj F
  let C := (Modules.pushforward I.subschemeι).obj N
  have hN : Modules.IsInvertible N := inv.pullback I.subschemeι
  have : N.IsQuasicoherent := N.isQuasicoherent_of_locallyTrivial hN.exists_trivialization
  have : C.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
      I.subschemeι N
  have : F.IsQuasicoherent := F.isQuasicoherent_of_locallyTrivial inv.exists_trivialization
  obtain ⟨finite, vanish, rank⟩ :=
    TwoAffineOpenCover.finite_H0_and_subsingleton_H1_sectionsOf_pushforward_of_isFinite
      x I.subschemeι hZ N hN 𝒱
  have finiteC : (toOModulePresheaf x C).CechFinite 𝒱.toOrderedAffineCover :=
    (cechFinite_toOrderedAffineCover_iff (toOModulePresheaf x C) 𝒱).mpr
      ⟨finite, inferInstanceAs
      (Module.Finite k (𝒱.sectionsOf x C).H1)⟩
  have value : 𝒱.eulerNumber x C = (r : ℤ) := by
    have zero : Module.finrank k (𝒱.sectionsOf x C).H1 = 0 := Module.finrank_zero_of_subsingleton
    have dim : Module.finrank k (𝒱.sectionsOf x C).H0 = r :=
      (rank (IsLocalRing.closedPoint k)).trans (hdeg _)
    rw [TwoAffineOpenCover.eulerNumber, zero, dim, Nat.cast_zero, sub_zero]
  exact (𝒱.eulerNumber_exact x S exactS model middle right
    (cechFinite_ofModules_of_locallyTrivial x L hL.exists_trivialization _)
    (cechFinite_ofModules_of_locallyTrivial x F inv.exists_trivialization _) finiteC).trans
    (congrArg (𝒱.eulerNumber x L + ·) value)

end IdealSheafData.IsInvertible

end AlgebraicGeometry.Scheme
