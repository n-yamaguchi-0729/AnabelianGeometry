/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPCharacters
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerPrimeProduct
public import Nyll.ProCGroups.Abelian.PrimaryQuotientProduct

/-!
# Full profinite coordinates of the abelian fundamental group of a curve

The canonical primary quotients carry the geometric rank obtained from finite
étale characters. Assembling their (p)-adic coordinates gives full profinite
integer coordinates in characteristic zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve ClassFormation
open ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.GeometricFundamentalGroup

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private def profiniteIntegerCoordinates (d : ℕ) :
    (Fin d → Multiplicative ZHat) ≃ₜ*
      (∀ p : Nat.Primes, Fin d → ULift.{1} (Multiplicative ℤ_[p.val])) := by
  let E := zHatRingEquivProfiniteIntegerPrimeProduct
  let m : (Fin d → Multiplicative ZHat) →ₜ*
      (∀ p : Nat.Primes, Fin d → ULift.{1} (Multiplicative ℤ_[p.val])) :=
    { toFun a p i := ⟨Multiplicative.ofAdd (E (a i).toAdd p)⟩
      map_one' := funext fun p => funext fun _ =>
        congrArg (fun t => (⟨Multiplicative.ofAdd (t p)⟩ : ULift.{1} _)) E.map_zero
      map_mul' a b := funext fun p => funext fun i =>
        congrArg (fun t => (⟨Multiplicative.ofAdd (t p)⟩ : ULift.{1} _))
          (E.map_add (a i).toAdd (b i).toAdd)
      continuous_toFun := continuous_pi fun p => continuous_pi fun i =>
        continuous_uliftUp.comp (continuous_ofAdd.comp ((continuous_apply p).comp
          (isHomeomorph_zHatRingEquivProfiniteIntegerPrimeProduct.continuous.comp
            (continuous_toAdd.comp (continuous_apply i))))) }
  apply ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 m.toMonoidHom m.continuous
  constructor
  · intro a b h
    funext i
    apply Multiplicative.ext
    apply E.injective
    funext p
    exact congrArg (fun f => (f p i).down.toAdd) h
  · intro v
    refine ⟨fun i => Multiplicative.ofAdd (E.symm (fun p => (v p i).down.toAdd)), ?_⟩
    funext p i
    exact congrArg (fun t => (⟨Multiplicative.ofAdd (t p)⟩ : ULift.{1} _))
      (E.apply_symm_apply (fun q => (v q i).down.toAdd))

private def padicCoordinateReindex {S : Type 1} {d p : ℕ} [Fact p.Prime]
    (e : Fin d ≃ S) :
    (S → ULift.{1} (Multiplicative ℤ_[p])) ≃ₜ* (Fin d → ULift.{1} (Multiplicative ℤ_[p])) where
  toFun x i := x (e i)
  invFun x i := x (e.symm i)
  left_inv x := funext fun i => congrArg x (e.apply_symm_apply i)
  right_inv x := funext fun i => congrArg x (e.symm_apply_apply i)
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_apply (e i)
  continuous_invFun := continuous_pi fun i => continuous_apply (e.symm i)

/-- The full topological abelianization of the geometric fundamental group of
an open smooth curve over an algebraically closed field of characteristic zero
has rank (2g+max(r-1,0)) over the profinite integers. -/
theorem exists_profiniteIntegerProductEquiv_curveAbelianization
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    Nonempty (TopologicalAbelianization (Aut (FiniteEtale.fiber xi)) ≃ₜ*
      (Fin (2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1)) → Multiplicative ZHat)) := by
  classical
  let G := Aut (FiniteEtale.fiber xi)
  let A := TopologicalAbelianization G
  let : TotallyDisconnectedSpace A :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  let d := 2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1)
  have localEquiv (p : Nat.Primes) :
      Nonempty (PrimaryQuotient A p ≃ₜ*
        (Fin d → ULift.{1} (Multiplicative ℤ_[p.val]))) := by
    have hp : IsUnit (p.val : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
    obtain ⟨s, hs, ⟨e⟩⟩ := exists_padicProductEquiv_abelianProP_curve M j p.val hp xi
    let b : s ≃ Fin d := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)
    exact ⟨e.trans (padicCoordinateReindex b.symm)⟩
  let e (p : Nat.Primes) := (localEquiv p).some
  let E : (∀ p : Nat.Primes, PrimaryQuotient A p) ≃ₜ*
      (∀ p : Nat.Primes, Fin d → ULift.{1} (Multiplicative ℤ_[p.val])) :=
    { toMulEquiv := MulEquiv.piCongrRight fun p => (e p).toMulEquiv
      continuous_toFun := continuous_pi fun p => (e p).continuous.comp (continuous_apply p)
      continuous_invFun := continuous_pi fun p => (e p).symm.continuous.comp (continuous_apply p) }
  exact ⟨((primaryQuotientProductEquiv A).trans E).trans (profiniteIntegerCoordinates d).symm⟩

/-- For genus one with at most one boundary point the full abelianization
has two profinite-integer coordinates. -/
theorem exists_profiniteIntegerProductEquiv_genusOneAbelianization
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (hg : genusFF K F = 1) (hb : Nat.card (M.openBoundaryPlaces j) ≤ 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    Nonempty (TopologicalAbelianization (Aut (FiniteEtale.fiber xi)) ≃ₜ*
      (Fin 2 → Multiplicative ZHat)) := by
  have h := exists_profiniteIntegerProductEquiv_curveAbelianization M j xi
  rw [hg, Nat.sub_eq_zero_of_le hb] at h
  exact h

end AnabelianGeometry.GeometricFundamentalGroup
