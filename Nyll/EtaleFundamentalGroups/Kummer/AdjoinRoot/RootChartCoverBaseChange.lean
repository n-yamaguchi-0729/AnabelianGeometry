/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootNormalizationAction
public import Mathlib.RingTheory.IsTensorProduct

/-! # Base change of a cover of a Kummer chart -/

public section

noncomputable section

open Polynomial JacobianVarieties.Kummer
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- If the original coefficients contain a primitive root, scalar extension
induces the exact isomorphism of their groups of roots of unity. -/
theorem rootOfUnityBaseChange_bijective [IsDomain R] [IsDomain S] [FaithfulSMul R S]
    {n : ℕ} (hn : 0 < n) (ζ : rootsOfUnity n R) (hζ : IsPrimitiveRoot (ζ.val : R) n) :
    Function.Bijective (rootOfUnityBaseChange R S n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let h := FaithfulSMul.algebraMap_injective R S
  let primitive : (primitiveRoots n R).Nonempty := ⟨_, (mem_primitiveRoots hn).mpr hζ⟩
  let e := rootsOfUnityEquivOfPrimitiveRoots (f := algebraMap R S) h primitive
  have heq : rootOfUnityBaseChange R S n = e.toMonoidHom := by
    ext ξ
    rfl
  rw [heq]
  exact e.bijective

/-- The coefficient extension of an actual root chart is its algebra
pushout, using the same map on the distinguished root. -/
theorem isPushout_rootChartBaseChange (a : R) (n : ℕ) :
    let D := AdjoinRoot (X ^ n - C a)
    let D' := AdjoinRoot (X ^ n - C (algebraMap R S a))
    let : Algebra D D' := rootBaseChangeRootAlgebra R S n a
    let : IsScalarTower R D D' := IsScalarTower.of_algebraMap_eq
      (fun r ↦ (rootBaseChangeRootAlgebra_base R S n a r).symm)
    Algebra.IsPushout R S D D' := by
  intro D D' aDD' hRDD'
  let : Algebra D (S ⊗[R] D) := Algebra.TensorProduct.rightAlgebra
  exact Algebra.IsPushout.of_equiv (R := R) (S := D) (rootBaseChangeAlgEquiv R S n a) rfl

/-- Base-changing a cover via the original coefficient ring or through
the actual base-changed root chart produces canonically isomorphic algebras. -/
@[expose] def rootChartCoverBaseChangeAlgEquiv (E : Type u) [CommRing E] [Algebra R E]
    (a : R) (n : ℕ) :
    let D := AdjoinRoot (X ^ n - C a)
    let D' := AdjoinRoot (X ^ n - C (algebraMap R S a))
    let : Algebra D D' := rootBaseChangeRootAlgebra R S n a
    ∀ [Algebra D E] [IsScalarTower R D E], (S ⊗[R] E) ≃ₐ[S] (D' ⊗[D] E) := by
  intro D D' aDD' aDE hRDE
  let : IsScalarTower R D D' := IsScalarTower.of_algebraMap_eq
    (fun r ↦ (rootBaseChangeRootAlgebra_base R S n a r).symm)
  let : Algebra.IsPushout R S D D' := isPushout_rootChartBaseChange R S a n
  exact (Algebra.IsPushout.cancelBaseChangeAlg R S D D' E).symm

theorem rootChartCoverBaseChangeAlgEquiv_tmul
    (E : Type u) [CommRing E] [Algebra R E] (a : R) (n : ℕ) :
    let D := AdjoinRoot (X ^ n - C a)
    let D' := AdjoinRoot (X ^ n - C (algebraMap R S a))
    let : Algebra D D' := rootBaseChangeRootAlgebra R S n a
    ∀ [Algebra D E] [IsScalarTower R D E] (s : S) (x : E),
      rootChartCoverBaseChangeAlgEquiv R S E a n (s ⊗ₜ[R] x) =
        algebraMap S D' s ⊗ₜ[D] x := by
  intro D D' aDD' aDE hRDE s x
  let : IsScalarTower R D D' := IsScalarTower.of_algebraMap_eq
    (fun r ↦ (rootBaseChangeRootAlgebra_base R S n a r).symm)
  let : Algebra.IsPushout R S D D' := isPushout_rootChartBaseChange R S a n
  exact Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul R S D D' E s x

/-- Applying a fixed scalar extension to every automorphism preserves
its multiplication and identity. -/
@[expose] def tensorProductAlgebraAutBaseChange (E : Type u) [CommRing E] [Algebra R E] :
    (E ≃ₐ[R] E) →* ((S ⊗[R] E) ≃ₐ[S] (S ⊗[R] E)) where
  toFun e := Algebra.TensorProduct.congr AlgEquiv.refl e
  map_one' := Algebra.TensorProduct.congr_refl
  map_mul' e f := by
    change Algebra.TensorProduct.congr AlgEquiv.refl (f.trans e) =
      (Algebra.TensorProduct.congr AlgEquiv.refl f).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl e)
    have hid : (AlgEquiv.refl : S ≃ₐ[S] S).trans AlgEquiv.refl = AlgEquiv.refl := by
      ext x
      rfl
    simpa only [hid] using Algebra.TensorProduct.congr_trans
      (AlgEquiv.refl : S ≃ₐ[S] S) AlgEquiv.refl f e

/-- The natural base-changed action on the cover scales the new root
coordinate according to the base-changed root of unity. -/
theorem rootChartCoverBaseChange_semilinear (E : Type u) [CommRing E] [Algebra R E]
    (a : R) (n : ℕ) :
    let D := AdjoinRoot (X ^ n - C a)
    let b := algebraMap R S a
    let D' := AdjoinRoot (X ^ n - C b)
    let : Algebra D D' := rootBaseChangeRootAlgebra R S n a
    ∀ [Algebra D E] [IsScalarTower R D E] (ζ : rootsOfUnity n R) (σ : E ≃ₐ[R] E),
      (∀ d : D, σ (algebraMap D E d) = algebraMap D E (kummerRootScale n a ζ d)) →
      let e := rootChartCoverBaseChangeAlgEquiv R S E a n
      ∀ d' : D',
        e (tensorProductAlgebraAutBaseChange R S E σ (e.symm (algebraMap D' (D' ⊗[D] E) d'))) =
          algebraMap D' (D' ⊗[D] E) (kummerRootScale n b (rootOfUnityBaseChange R S n ζ) d') := by
  intro D b D' aDD' aDE hRDE ζ σ hσ e
  let E' := D' ⊗[D] E
  let σ' := e.autCongr (tensorProductAlgebraAutBaseChange R S E σ)
  let j' := IsScalarTower.toAlgHom S D' E'
  let δ' := kummerRootScale n b (rootOfUnityBaseChange R S n ζ)
  let r := AdjoinRoot.root (X ^ n - C a)
  have hInclude (d : D) :
      e (1 ⊗ₜ[R] algebraMap D E d) = j' (algebraMap D D' d) := by
    rw [rootChartCoverBaseChangeAlgEquiv_tmul, map_one]
    change (1 : D') ⊗ₜ[D] algebraMap D E d = algebraMap D D' d ⊗ₜ[D] (1 : E)
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul d).symm
  have square : σ'.toAlgHom.comp j' = j'.comp δ' := by
    apply AdjoinRoot.algHom_ext
    change σ' (j' (AdjoinRoot.root (X ^ n - C b))) = j' (δ' (AdjoinRoot.root (X ^ n - C b)))
    rw [← rootBaseChangeRootAlgebra_root R S n a, ← hInclude r]
    change e (tensorProductAlgebraAutBaseChange R S E σ
      (e.symm (e (1 ⊗ₜ[R] algebraMap D E r)))) = j' (δ' (algebraMap D D' r))
    rw [e.symm_apply_apply]
    change e (Algebra.TensorProduct.map (AlgHom.id S S) σ.toAlgHom
      (1 ⊗ₜ[R] algebraMap D E r)) = j' (δ' (algebraMap D D' r))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, hσ, hInclude]
    exact congrArg j' (kummerRootScale_rootBaseChange R S a n ζ r)
  exact DFunLike.congr_fun square

end EtaleFundamentalGroups.Kummer
