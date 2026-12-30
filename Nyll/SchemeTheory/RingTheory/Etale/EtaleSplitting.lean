/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootExtraction

/-!
# Extensions and splittings of finite étale algebras
-/

@[expose] public section

universe u v w w'

open Polynomial in
/-- The Kummer root algebra is finite étale when the exponent and coefficient are units,
including over the zero ring. -/
theorem AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit
    {R : Type*} [CommRing R] (n : ℕ) (u : R) (hn : IsUnit (n : R)) (hu : IsUnit u) :
    Algebra.Etale R (AdjoinRoot (X ^ n - C u : R[X])) ∧
      Module.Finite R (AdjoinRoot (X ^ n - C u : R[X])) := by
  by_cases hn0 : n = 0
  · let S := AdjoinRoot (X ^ n - C u : R[X])
    have h0 : IsUnit (0 : R) := by simpa only [hn0, Nat.cast_zero] using hn
    have : Subsingleton R := (subsingleton_iff_zero_eq_one).mp (isUnit_zero_iff.mp h0)
    have : Subsingleton S := (algebraMap R S).codomain_trivial
    let e : R ≃ₐ[R] S := default
    exact ⟨Algebra.Etale.of_equiv e, Module.Finite.of_surjective e.toLinearMap e.surjective⟩
  · obtain ⟨v, rfl⟩ := hu
    exact ⟨Stacks.Kummer.etale_adjoinRoot_unit hn hn0 v, Stacks.Kummer.finite_adjoinRoot_unit hn0 v⟩

open scoped TensorProduct in
/-- The field-valued points of an algebra split by `R'` are indexed by its factors
once a map from `R'` to the field is chosen. -/
theorem AlgHom.nonempty_equiv_fin_of_tensorProduct_algEquiv_pi
    {A : Type u} [CommRing A] {R' : Type v} [CommRing R'] [Algebra A R']
    {B : Type w} [CommRing B] [Algebra A B] {d : ℕ}
    (φ : R' ⊗[A] B ≃ₐ[R'] (Fin d → R'))
    {Ω : Type w'} [Field Ω] [Algebra A Ω] (t₀ : R' →ₐ[A] Ω) :
    Nonempty ((B →ₐ[A] Ω) ≃ Fin d) := by
  let : Algebra R' Ω := t₀.toRingHom.toAlgebra
  have : IsScalarTower A R' Ω := IsScalarTower.of_algebraMap_eq fun a => (t₀.commutes a).symm
  let e : Ω ⊗[A] B ≃ₐ[Ω] (Fin d → Ω) :=
    (Algebra.TensorProduct.cancelBaseChange A R' Ω Ω B).symm.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) φ).trans
        ((Algebra.TensorProduct.piRight R' Ω Ω (fun _ : Fin d => R')).trans
          (AlgEquiv.piCongrRight fun _ => Algebra.TensorProduct.rid R' Ω Ω)))
  exact ⟨(AlgHom.liftEquiv A Ω B Ω).trans <|
    (e.arrowCongr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω)).trans <|
      (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω (Fin d → Ω)).trans <|
        (PrimeSpectrum.sigmaToPiHomeo (fun _ : Fin d => Ω)).toEquiv.symm.trans
          (Equiv.sigmaUnique (Fin d) (fun _ => PrimeSpectrum Ω))⟩

section Algebra_Etale_exists_finite_etale_faithfullyFlat_tensorProduct_algEquiv_pi_of_rankAtStalk_eq

/-!
# Finite étale splitting with prescribed rank

Use the finite split algebra supplied by Mathlib and recover the prescribed number of factors
from its rank at a prime of the covering algebra.
-/

open scoped TensorProduct

namespace Algebra.Etale


theorem exists_finite_etale_faithfullyFlat_tensorProduct_algEquiv_pi_of_rankAtStalk_eq
    (R : Type u) [CommRing R] (B : Type u) [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.Etale R B]
    (n : ℕ) (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) B p = n) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Module.Finite R R')
      (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R'),
      Nonempty ((R' ⊗[R] B) ≃ₐ[R'] (Fin n → R')) := by
  obtain ⟨T, hT, hRT, hflat, hfinite, hetale, hsplit⟩ :=
    Algebra.IsFiniteSplit.exists_tensorProduct_of_etale (R := R) (S := B) (funext hn)
  refine ⟨T, hT, hRT, hfinite, hetale, hflat, ?_⟩
  cases subsingleton_or_nontrivial T with
  | inl htrivial => exact ⟨default⟩
  | inr hnontrivial =>
    obtain ⟨m, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun T (T ⊗[R] B)
    obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := T)).mpr hnontrivial
    have hm : Module.rankAtStalk (R := T) (Fin m → T) p = m := by
      rw [Module.rankAtStalk_pi]
      simp only [Module.rankAtStalk_self, Pi.one_apply, finsum_eq_sum_of_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
    have hmn : m = n := calc
      m = Module.rankAtStalk (R := T) (Fin m → T) p := hm.symm
      _ = Module.rankAtStalk (R := T) (T ⊗[R] B) p :=
        congrFun (Module.rankAtStalk_eq_of_equiv e.symm.toLinearEquiv) p
      _ = Module.rankAtStalk (R := R) B (p.comap (algebraMap R T)) :=
        Module.rankAtStalk_baseChange p
      _ = n := hn _
    subst m
    exact ⟨e⟩

end Algebra.Etale

end Algebra_Etale_exists_finite_etale_faithfullyFlat_tensorProduct_algEquiv_pi_of_rankAtStalk_eq

section Algebra_Etale_exists_finite_etale_faithfullyFlat_tensorProduct_algEquiv_pi

/-!
# Algebra Etale exists finite etale faithfully Flat tensor Product alg Equiv pi
-/

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_Etale_exists_finite_etale_faithfullyFlat_tensorProduct_algEquiv_pi

open scoped TensorProduct


theorem _root_.Algebra.Etale.exists_finite_etale_faithfullyFlat_tensorProduct_algEquiv_pi
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Module.Finite R R')
      (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R') (_ : IsNoetherianRing R'),
      Nonempty ((R' ⊗[R] B) ≃ₐ[R'] (Fin (Module.finrank R B) → R')) := by
  let _ : Module.Free R B := Module.free_of_flat_of_isLocalRing
  have hrank : Module.rankAtStalk (R := R) B = Module.finrank R B := by
    funext p
    rw [Module.rankAtStalk_eq_finrank_of_free]
  obtain ⟨T, hT, hRT, hflat, hfinite, hetale, hsplit⟩ :=
    Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hrank
  refine ⟨T, hT, hRT, hfinite, hetale, hflat, Algebra.FiniteType.isNoetherianRing R T, ?_⟩
  cases subsingleton_or_nontrivial T with
  | inl htrivial => exact ⟨default⟩
  | inr hnontrivial =>
    obtain ⟨m, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun T (T ⊗[R] B)
    have hm : Module.finrank R B = m := calc
      _ = Module.finrank T (T ⊗[R] B) := Module.finrank_baseChange.symm
      _ = Module.finrank T (Fin m → T) := e.toLinearEquiv.finrank_eq
      _ = m := Module.finrank_fin_fun T
    subst m
    exact ⟨e⟩

end Algebra_Etale_exists_finite_etale_faithfullyFlat_tensorProduct_algEquiv_pi
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation

end Algebra_Etale_exists_finite_etale_faithfullyFlat_tensorProduct_algEquiv_pi
