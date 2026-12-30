/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.UnitAbsorption.PureRadical
public import Mathlib.RingTheory.TensorProduct.Finite
public import StacksFrontier.RingTheory.Nagata.PthRoot

/-!
# Finite-etale unit absorption after a higher radical base change

If `e ∣ N`, the pure `e`-th root cover of an element maps canonically to
the pure `N`-th root cover by sending the first root to the `(N / e)`-th
power of the second.  This is the integral map needed to base change the
finite-etale unit factor supplied by the DVR Abhyankar calculation from the
ramification-index root to a prescribed larger root cover.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open scoped TensorProduct
open Polynomial
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v w x

/-- The canonical map from an `e`-th pure root cover to an `N`-th pure root
cover when `e ∣ N`. -/
def adjoinRootPowerMapOfDvd
    {A : Type u} [CommRing A] {e N : ℕ} (hdiv : e ∣ N) (a : A) :
    AdjoinRoot (X ^ e - C a) →ₐ[A] AdjoinRoot (X ^ N - C a) := by
  apply AdjoinRoot.liftAlgHom (X ^ e - C a) (Algebra.ofId A _)
    (AdjoinRoot.root (X ^ N - C a) ^ (N / e))
  change aeval (AdjoinRoot.root (X ^ N - C a) ^ (N / e))
    (X ^ e - C a) = 0
  rw [map_sub, map_pow, aeval_X, aeval_C]
  rw [← pow_mul, Nat.div_mul_cancel hdiv]
  rw [Stacks.Nagata.PthRootDescent.root_pow_eq, sub_self]

@[simp]
theorem adjoinRootPowerMapOfDvd_root
    {A : Type u} [CommRing A] {e N : ℕ} (hdiv : e ∣ N) (a : A) :
    adjoinRootPowerMapOfDvd hdiv a
        (AdjoinRoot.root (X ^ e - C a)) =
      AdjoinRoot.root (X ^ N - C a) ^ (N / e) := by
  simp only [adjoinRootPowerMapOfDvd, AdjoinRoot.liftAlgHom_root]

/-- The actual finite-etale unit factor at ramification index `e` remains
finite etale after base change to any prescribed `N`-th uniformizer root
with `e ∣ N`.

The prescribed `e`-th root fed to unit absorption is constructed as the
`(N / e)`-th power of the given `N`-th root.  Thus neither this compatibility
nor the finite-etale conclusion is a hypothesis. -/
theorem exists_finiteEtale_unitFactor_etale_over_higherUniformizerRoot
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, w} K) (target : DVF.{v, x} L)
    [base.valuation.HasExtension target.valuation]
    [CharZero base.residueField]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (hvarpi : base.valuation.IsUniformizer (varpi : K))
    (pi : target.valuationSubring)
    (unit : target.valuationSubringˣ)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hdecomp :
      integerMap base target varpi =
        (unit : target.valuationSubring) *
          pi ^ ramificationIndex base target)
    (N : ℕ) (hdiv : ramificationIndex base target ∣ N)
    (beta : AlgebraicClosure L)
    (hbetaPow :
      beta ^ N = algebraMap K (AlgebraicClosure L) (varpi : K)) :
    ∃ (delta : AlgebraicClosure L) (q : target.valuationSubring[X])
      (unitFactorEquiv :
        AdjoinRoot (q.map (algebraMap target.valuationSubring L)) ≃ₐ[L]
          IntermediateField.adjoin L ({delta} : Set (AlgebraicClosure L)))
      (radicalToUnitFactor :
        AdjoinRoot
            (X ^ ramificationIndex base target - C varpi) →ₐ[base.valuationSubring]
          AdjoinRoot q),
      delta ^ ramificationIndex base target =
          algebraMap L (AlgebraicClosure L) (unit : L) ∧
        beta ^ (N / ramificationIndex base target) =
          delta * algebraMap L (AlgebraicClosure L) (pi : L) ∧
          q.Monic ∧
            q.map (algebraMap target.valuationSubring L) = minpoly L delta ∧
              Algebra.Etale target.valuationSubring (AdjoinRoot q) ∧
                Module.Finite target.valuationSubring (AdjoinRoot q) ∧
                  (IntermediateField.adjoin L
                      ({delta} : Set (AlgebraicClosure L))).restrictScalars K =
                    (IsScalarTower.toAlgHom K L
                        (AlgebraicClosure L)).fieldRange ⊔
                      IntermediateField.adjoin K
                        ({beta ^ (N / ramificationIndex base target)} :
                          Set (AlgebraicClosure L)) ∧
                    unitFactorEquiv
                        (AdjoinRoot.root
                          (q.map (algebraMap target.valuationSubring L))) =
                      IntermediateField.AdjoinSimple.gen L delta ∧
                      radicalToUnitFactor
                          (AdjoinRoot.root
                            (X ^ ramificationIndex base target - C varpi)) =
                        AdjoinRoot.root q *
                          algebraMap target.valuationSubring
                            (AdjoinRoot q) pi ∧
                        (letI : Algebra
                            (AdjoinRoot
                              (X ^ ramificationIndex base target - C varpi))
                            (AdjoinRoot q) :=
                          radicalToUnitFactor.toRingHom.toAlgebra
                         Algebra.Etale
                            (AdjoinRoot
                              (X ^ ramificationIndex base target - C varpi))
                            (AdjoinRoot q)) ∧
                        (let Rₑ := AdjoinRoot
                            (X ^ ramificationIndex base target - C varpi)
                         let Rₙ := AdjoinRoot (X ^ N - C varpi)
                         let Cq := AdjoinRoot q
                         let higherRootMap : Rₑ →ₐ[base.valuationSubring] Rₙ :=
                           adjoinRootPowerMapOfDvd hdiv varpi
                         letI : Algebra Rₑ Rₙ :=
                           higherRootMap.toRingHom.toAlgebra
                         letI : Algebra Rₑ Cq :=
                           radicalToUnitFactor.toRingHom.toAlgebra
                         let Tₙ := Rₙ ⊗[Rₑ] Cq
                         (Algebra.Etale Rₙ Tₙ ∧
                           Module.Finite Rₙ Tₙ)) := by
  let e := ramificationIndex base target
  have he_ne : e ≠ 0 := (dvfRamificationIndex_pos base target).ne'
  let alpha : AlgebraicClosure L := beta ^ (N / e)
  have halphaPow :
      alpha ^ e = algebraMap K (AlgebraicClosure L) (varpi : K) := by
    rw [show alpha ^ e = beta ^ ((N / e) * e) by
      simp only [alpha, pow_mul]]
    rw [Nat.div_mul_cancel hdiv, hbetaPow]
  obtain ⟨delta, q, unitFactorEquiv, radicalToUnitFactor,
      hdeltaPow, halpha, hqMonic, hqMap, _hqDvd, hqEtale, hqFinite,
      hCompositum, hUnitFactorRoot, hRadicalToUnitFactorRoot,
      hPureEtale⟩ :=
    exists_finiteEtale_unitFactor_etale_over_prescribed_uniformizerRoot
      base target varpi hvarpi pi unit hpi hdecomp alpha halphaPow
  let Rₑ := AdjoinRoot (X ^ e - C varpi)
  let Rₙ := AdjoinRoot (X ^ N - C varpi)
  let Cq := AdjoinRoot q
  let higherRootMap : Rₑ →ₐ[base.valuationSubring] Rₙ :=
    adjoinRootPowerMapOfDvd hdiv varpi
  let : Algebra Rₑ Rₙ := higherRootMap.toRingHom.toAlgebra
  let : Algebra Rₑ Cq := radicalToUnitFactor.toRingHom.toAlgebra
  let : IsScalarTower base.valuationSubring Rₑ Cq :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (radicalToUnitFactor.commutes z).symm
  let : Module.Finite base.valuationSubring Rₑ :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite _ _ varpi _ ⟨he_ne⟩
  let : Module.Finite target.valuationSubring Cq := hqFinite
  let : Module.Finite base.valuationSubring Cq :=
    Module.Finite.trans target.valuationSubring Cq
  let : Module.Finite Rₑ Cq :=
    Module.Finite.of_restrictScalars_finite
      base.valuationSubring Rₑ Cq
  let : Algebra.Etale Rₑ Cq := hPureEtale
  have hHigherEtale : Algebra.Etale Rₙ (Rₙ ⊗[Rₑ] Cq) := by
    infer_instance
  have hHigherFinite : Module.Finite Rₙ (Rₙ ⊗[Rₑ] Cq) := by
    exact Module.Finite.base_change Rₑ Rₙ Cq
  exact ⟨delta, q, unitFactorEquiv, radicalToUnitFactor,
    hdeltaPow, halpha, hqMonic, hqMap, hqEtale, hqFinite,
    hCompositum, hUnitFactorRoot, hRadicalToUnitFactorRoot,
    hPureEtale, hHigherEtale, hHigherFinite⟩

end EtaleFundamentalGroups.Kummer

end
