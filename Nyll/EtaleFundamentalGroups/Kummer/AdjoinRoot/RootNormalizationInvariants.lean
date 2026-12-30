/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootScalingInvariants
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothBaseChange
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Iterated

/-! # Normalization before and after a Kummer root extension -/

@[expose] public section

noncomputable section

open Polynomial JacobianVarieties.Kummer

namespace EtaleFundamentalGroups.Kummer

universe u

/-- A primitive scaling of the full degree fixes exactly the image of the
coefficient ring in the adjoined-root algebra. -/
theorem kummerRootScale_full_order_fixed_iff
    {L : Type u} [CommRing L] [IsDomain L] (a : L) {n : ℕ} (hn : 0 < n)
    (ζ : rootsOfUnity n L) (hζ : IsPrimitiveRoot (ζ.val : L) n)
    (x : AdjoinRoot (X ^ n - C a)) :
    kummerRootScale n a ζ x = x ↔ ∃ b : L, algebraMap L _ b = x := by
  constructor
  · have h (k : ℕ) (hk : n * 1 = k) (η : rootsOfUnity k L) (hη : IsPrimitiveRoot (η.val : L) n)
        (y : AdjoinRoot (X ^ k - C a)) (hy : kummerRootScale k a η y = y) :
        ∃ b : L, algebraMap L _ b = y := by
      subst k
      let f := kummerRootPowerHom a n 1
      have hRange := (kummerRootPowerHom_injective_and_range a hn zero_lt_one η hη).2
      have hy' : y ∈ f.range := by
        rw [show f.range = _ from hRange, AlgHom.mem_equalizer]
        exact hy
      obtain ⟨z, hz⟩ := hy'
      obtain ⟨b, hb⟩ := (algebraMap_bijective_adjoinRootOne a).surjective z
      exact ⟨b, (f.commutes b).symm.trans ((congrArg f hb).trans hz)⟩
    exact h n (Nat.mul_one n) ζ hζ x
  · rintro ⟨b, rfl⟩
    exact (kummerRootScale n a ζ).commutes b

/-- In the actual coefficient extension of a Kummer chart, the elements
integral over the root chart and fixed by the full primitive scaling are
exactly the image of the integral closure before taking the root. -/
theorem integralClosure_map_eq_rootNormalization_fixed
    (R L : Type u) [CommRing R] [CommRing L] [IsDomain L] [Algebra R L]
    (a : R) (n : ℕ) (hn : 0 < n) (ζ : rootsOfUnity n L) (hζ : IsPrimitiveRoot (ζ.val : L) n) :
    let D := AdjoinRoot (X ^ n - C a)
    let b := algebraMap R L a
    let T := AdjoinRoot (X ^ n - C b)
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq
      (fun r ↦ (rootBaseChangeRootAlgebra_base R L n a r).symm)
    let σ := (kummerRootScale n b ζ).restrictScalars R
    (integralClosure R L).map (IsScalarTower.toAlgHom R L T) =
      (integralClosure D T).restrictScalars R ⊓ AlgHom.equalizer σ (AlgHom.id R T) := by
  intro D b T aDT hRDT σ
  let i := IsScalarTower.toAlgHom R L T
  let : Module.FaithfullyFlat L T := faithfullyFlat_adjoinRoot_X_pow_sub_C hn b
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective L T
  let : Module.Finite R D :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite _ _ a _ ⟨hn.ne'⟩
  let : Algebra.IsIntegral R D := Algebra.IsIntegral.of_finite R D
  ext x
  rw [Subalgebra.mem_map]
  change (∃ y : L, IsIntegral R y ∧ i y = x) ↔ IsIntegral D x ∧ kummerRootScale n b ζ x = x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(hy.map i).tower_top, (kummerRootScale n b ζ).commutes y⟩
  · rintro ⟨hx, hfix⟩
    obtain ⟨y, hy⟩ := (kummerRootScale_full_order_fixed_iff b hn ζ hζ x).mp hfix
    have hy' : IsIntegral R (i y) := hy.symm ▸ isIntegral_trans (R := R) x hx
    exact ⟨y, (isIntegral_algHom_iff i hi).mp hy', hy⟩

end EtaleFundamentalGroups.Kummer
