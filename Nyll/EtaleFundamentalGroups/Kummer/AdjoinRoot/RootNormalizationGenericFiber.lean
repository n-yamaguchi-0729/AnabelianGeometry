/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothBaseChange
public import Nyll.EtaleFundamentalGroups.Kummer.GenericTensor.IntegralClosure.Product
public import Nyll.SchemeTheory.RingTheory.GenericFiber.Finite

/-! # The coefficient presentation of a Kummer generic tensor product -/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Adjoining the same root to the cover field gives its base change to
the root chart's fraction field. The isomorphism uses the original
coefficient maps and is linear over the whole root chart. -/
def rootNormalizationGenericTensorAlgEquiv
    (R K F L : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field F] [Algebra R F] [Algebra K F] [IsScalarTower R K F]
    [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (a : R) (n : ℕ) (hn : 0 < n) :
    let D := AdjoinRoot (X ^ n - C a)
    let T := AdjoinRoot (X ^ n - C (algebraMap R L a))
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    ∀ [IsDomain D] [Algebra D F] [IsFractionRing D F] [IsScalarTower R D F],
      let G := F ⊗[K] L
      let : Algebra D G := genericTensorProductLeftScalarAlgebra
      T ≃ₐ[D] G := by
  intro D T aDT hD aDF hF hRDF G aDG
  let : Module.Finite R D :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite _ _ a _ ⟨hn.ne'⟩
  let eF : K ⊗[R] D ≃ₐ[K] F := finiteGenericFiberAlgEquiv
  let e₀ : L ⊗[R] D ≃ₐ[L] T := rootBaseChangeAlgEquiv R L n a
  let eL : T ≃ₐ[L] L ⊗[K] F := e₀.symm.trans
    ((Algebra.TensorProduct.cancelBaseChange R K L L D).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) eF))
  refine AlgEquiv.ofCommutes
    (eL.toRingEquiv.trans (Algebra.TensorProduct.comm K L F).toRingEquiv) fun d ↦ ?_
  change (Algebra.TensorProduct.comm K L F) (eL (e₀ (1 ⊗ₜ[R] d))) =
    algebraMap D F d ⊗ₜ[K] (1 : L)
  simp only [eL, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, map_one,
    Algebra.TensorProduct.comm_tmul]
  change (eF ((1 : K) ⊗ₜ[R] d)) ⊗ₜ[K] (1 : L) = _
  have hd : eF ((1 : K) ⊗ₜ[R] d) = algebraMap D F d :=
    (finiteGenericFiberAlgEquiv_tmul (R := R) (E := F) (1 : K) d).trans (by rw [map_one, one_mul])
  rw [hd]

end EtaleFundamentalGroups.Kummer
