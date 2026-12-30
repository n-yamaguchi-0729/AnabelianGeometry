/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import StacksFrontier.Algebra.Module.Projective.Invertible
import StacksFrontier.RingTheory.BaseChangeAlongSurjection

/-! Rank-one invertible modules and base change. -/

@[expose] public section

universe u v

/-- A finite projective module is invertible if every field-valued fibre has rank one. -/
theorem Module.Invertible.of_projective_of_forall_finrank_eq_one
    {A : Type u} [CommRing A] (P : Type v) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    (h : ∀ (K : Type u) [Field K] [Algebra A K], Module.finrank K (TensorProduct A K P) = 1) :
    Module.Invertible A P := by
  apply invertible_of_finite_projective_rankAtStalk_one
  funext p
  exact (Module.rankAtStalk_eq (R := A) (M := P) p).trans (h p.asIdeal.ResidueField)

/-- Invertibility transfers across a ring equivalence respecting the scalar actions. -/
theorem Module.Invertible.of_ringEquiv
    {R R' : Type u} [CommRing R] [CommRing R'] (σ : R ≃+* R')
    (M : Type v) [AddCommGroup M] [Module R' M] [Module.Invertible R' M]
    [Module R M] (hσ : ∀ (r : R) (m : M), r • m = σ r • m) :
    Module.Invertible R M := by
  let : Algebra R' R := σ.symm.toRingHom.toAlgebra
  let : IsScalarTower R' R M := IsScalarTower.of_algebraMap_smul fun r m ↦ by
    change σ.symm r • m = r • m
    rw [hσ, σ.apply_symm_apply]
  have hσ' : Function.Bijective (algebraMap R' R) := σ.symm.bijective
  have hbc : IsBaseChange R (LinearMap.id : M →ₗ[R'] M) := by
    apply IsBaseChange.of_surjective_of_ker_eq_ker_smul_top hσ'.surjective
      Function.surjective_id
    rw [LinearMap.ker_id, (RingHom.injective_iff_ker_eq_bot _).mp hσ'.injective,
      Submodule.bot_smul]
  let e :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange R' R (Module.Dual R' M) M).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
        (Module.Invertible.linearEquiv R' M) ≪≫ₗ TensorProduct.AlgebraTensorModule.rid R' R R
  let : Module.Invertible R (TensorProduct R' R M) := Module.Invertible.right e
  exact Module.Invertible.congr hbc.equiv

open TensorProduct in
/-- A finite flat module of rank one has rank one after base change to a field. -/
theorem Module.finrank_baseChange_eq_one_of_rankAtStalk_eq_one
    {R : Type u} [CommRing R] (P : Type u) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Flat R P]
    (h : ∀ 𝔭, Module.rankAtStalk (R := R) P 𝔭 = 1)
    (K : Type u) [Field K] [Algebra R K] :
    Module.finrank K (K ⊗[R] P) = 1 := by
  let q : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have hq := (Module.rankAtStalk_baseChange (M := P) q).trans
    (h (q.comap (algebraMap R K)))
  simpa only [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] using hq
