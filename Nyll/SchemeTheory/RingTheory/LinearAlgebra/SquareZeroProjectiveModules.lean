/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nakayama
public import StacksFrontier.LinearAlgebra.TensorProduct.BaseRingAddEquiv
public import StacksFrontier.RingTheory.Module.Projective.Lifting

import StacksFrontier.RingTheory.Module.Projective.NilpotentIdeal

/-! Lifting finite projective modules across a square-zero quotient. -/

@[expose] public section

universe u

open TensorProduct

private theorem squareZero_isLocallyNilpotent
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥) : I.IsLocallyNilpotent := by
  intro x hx
  exact ⟨2, Ideal.mem_bot.mp (hI ▸ Ideal.pow_mem_pow hx 2)⟩

/-- Finite projective modules lift across a square-zero quotient by Stacks Tag 0D47. -/
theorem Module.Projective.exists_baseChange_quotient_iso_of_squareZero
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (P : Type u) [AddCommGroup P] [Module (R ⧸ I) P]
    [Module.Projective (R ⧸ I) P] [Module.Finite (R ⧸ I) P] :
    ∃ (P' : Type u) (_ : AddCommGroup P') (_ : Module R P'),
      Module.Projective R P' ∧ Module.Finite R P' ∧
      Nonempty (((R ⧸ I) ⊗[R] P') ≃ₗ[R ⧸ I] P) := by
  obtain ⟨P', hAdd, hModule, hFin, hProj, ⟨e⟩⟩ :=
    lift_finite_projective_of_locallyNilpotent I (squareZero_isLocallyNilpotent I hI) P
  let eR := quotTensorEquivQuotSMul P' I
  let eQ : (R ⧸ I) ⊗[R] P' ≃ₗ[R ⧸ I] (P' ⧸ (I • (⊤ : Submodule R P'))) :=
    { toEquiv := eR.toEquiv
      map_add' := eR.map_add
      map_smul' := fun a x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact eR.map_smul r x }
  exact ⟨P', hAdd, hModule, hProj, hFin, ⟨eQ.trans e⟩⟩

/-- A lift of the isomorphism of reductions can be chosen to induce the given isomorphism. -/
theorem Module.Projective.exists_linearEquiv_of_baseChange_quotient_of_squareZero_of_compat
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (P₁ P₂ : Type u) [AddCommGroup P₁] [AddCommGroup P₂] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Finite R P₁]
    [Module.Projective R P₂] [Module.Finite R P₂]
    (e : ((R ⧸ I) ⊗[R] P₁) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] P₂)) :
    ∃ σ' : P₁ ≃ₗ[R] P₂, ∀ p : P₁, (1 : R ⧸ I) ⊗ₜ[R] σ' p = e ((1 : R ⧸ I) ⊗ₜ[R] p) := by
  let e₁ := quotTensorEquivQuotSMul P₁ I
  let e₂ := quotTensorEquivQuotSMul P₂ I
  let reduction := e₁.symm.trans ((e.restrictScalars R).trans e₂)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property (I • (⊤ : Submodule R P₂)).mkQ
    (reduction.toLinearMap ∘ₗ (I • (⊤ : Submodule R P₁)).mkQ) (Submodule.mkQ_surjective _)
  have hsurj : Function.Surjective ((I • (⊤ : Submodule R P₂)).mkQ ∘ₗ f) := by
    rw [hf]
    exact reduction.surjective.comp (Submodule.mkQ_surjective _)
  have hker := LinearMap.ker_le_of_comp_mkQ_eq_of_injective hf reduction.injective
  have hbij := LinearMap.bijective_of_isNilpotent_of_ker_le_smul_top ⟨2, hI⟩ f hsurj hker
  refine ⟨LinearEquiv.ofBijective f hbij, fun p => e₂.injective ?_⟩
  have hq := LinearMap.congr_fun hf p
  change Submodule.Quotient.mk (f p) = e₂ (e (e₁.symm (Submodule.Quotient.mk p))) at hq
  change e₂ ((1 : R ⧸ I) ⊗ₜ[R] f p) = e₂ (e ((1 : R ⧸ I) ⊗ₜ[R] p))
  simpa only [e₁, e₂, quotTensorEquivQuotSMul_mk_one_tmul, quotTensorEquivQuotSMul_symm_mk] using hq

/-- Isomorphic reductions lift to isomorphic finite projective modules. -/
theorem Module.Projective.nonempty_linearEquiv_of_baseChange_quotient_of_squareZero
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (P₁ P₂ : Type u) [AddCommGroup P₁] [AddCommGroup P₂] [Module R P₁] [Module R P₂]
    [Module.Projective R P₁] [Module.Finite R P₁]
    [Module.Projective R P₂] [Module.Finite R P₂]
    (e : ((R ⧸ I) ⊗[R] P₁) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] P₂)) :
    Nonempty (P₁ ≃ₗ[R] P₂) := by
  obtain ⟨lift, _⟩ :=
    Module.Projective.exists_linearEquiv_of_baseChange_quotient_of_squareZero_of_compat I hI P₁ P₂ e
  exact ⟨lift⟩

/-- A square-zero ideal maps to zero in every field, so field-valued
ranks are read on the reduction. -/
theorem Module.finrank_baseChange_eq_of_quotient_squareZero_linearEquiv
    {R : Type u} [CommRing R] (J : Ideal R) (hJ : J ^ 2 = ⊥)
    {S : Type u} [CommRing S] (φ : R ⧸ J ≃+* S)
    (P : Type u) [AddCommGroup P] [Module S P]
    (P' : Type u) [AddCommGroup P'] [Module R P'] {n : ℕ}
    (hrk : ∀ (K : Type u) [Field K] [Algebra S K], Module.finrank K (K ⊗[S] P) = n) :
    let : Module (R ⧸ J) P := Module.compHom P φ.toRingHom
    ((R ⧸ J) ⊗[R] P' ≃ₗ[R ⧸ J] P) →
    ∀ (K : Type u) [Field K] [Algebra R K], Module.finrank K (K ⊗[R] P') = n := by
  intro quotientModule iso K _ _
  have hJK (x : R) (hx : x ∈ J) : algebraMap R K x = 0 :=
    ((squareZero_isLocallyNilpotent J hJ x hx).map (algebraMap R K)).eq_zero
  let : Algebra (R ⧸ J) K := (Ideal.Quotient.lift J (algebraMap R K) hJK).toAlgebra
  let : IsScalarTower R (R ⧸ J) K := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun a => (Ideal.Quotient.lift_mk J (algebraMap R K) hJK).symm)
  let eQ : K ⊗[R] P' ≃ₗ[K] K ⊗[R ⧸ J] P :=
    (AlgebraTensorModule.cancelBaseChange R (R ⧸ J) K K P').symm.trans
      (LinearEquiv.baseChange (R ⧸ J) K ((R ⧸ J) ⊗[R] P') P iso)
  let : Algebra S K := ((algebraMap (R ⧸ J) K).comp φ.symm.toRingHom).toAlgebra
  have hscalar (r : R ⧸ J) (c : K) : r • c = φ r • c := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change algebraMap (R ⧸ J) K r * c = algebraMap (R ⧸ J) K (φ.symm (φ r)) * c
    rw [φ.symm_apply_apply]
  let e : K ⊗[R ⧸ J] P ≃+ K ⊗[S] P :=
    TensorProduct.addEquivOfRingEquiv φ (AddEquiv.refl K) (AddEquiv.refl P) hscalar (fun _ _ => rfl)
  let eK : K ⊗[R ⧸ J] P ≃ₗ[K] K ⊗[S] P := AddEquiv.toLinearEquiv e fun c x => by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
        rw [smul_tmul']
        change (c • a) ⊗ₜ[S] b = c • (a ⊗ₜ[S] b)
        rw [smul_tmul']
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  exact (eQ.trans eK).finrank_eq.trans (hrk K)
