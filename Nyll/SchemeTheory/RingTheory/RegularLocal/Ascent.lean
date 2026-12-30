/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Nyll.SchemeTheory.RingTheory.Differentials.Basic
import StacksFrontier.RingTheory.Spectrum.Prime.FiberLocalization
import StacksFrontier.RingTheory.FormallySmooth.Field
import StacksFrontier.RingTheory.MinimalPrimes.Reduced

import StacksFrontier.RingTheory.GeometricallyReduced.Localization
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

/-! # Regular polynomial fibres and separability at generic points -/

public section

universe u

open Polynomial

theorem kmf2_polyasc_isRegularLocalRing_quotient_fiber
    (R : Type u) [CommRing R] (P : Ideal (Polynomial R)) [P.IsPrime] :
    IsRegularLocalRing
      (Localization.AtPrime P ⧸
        Ideal.map (algebraMap (Polynomial R) (Localization.AtPrime P))
          (Ideal.map Polynomial.C (P.under R))) := by
  let p := P.under R
  have : p.IsPrime := inferInstanceAs (P.under R).IsPrime
  have : P.LiesOver p := ⟨rfl⟩
  have : IsRegularRing (p.Fiber (Polynomial R)) :=
    IsRegularRing.of_ringEquiv (polyEquivTensor R p.ResidueField).toRingEquiv
  have : IsRegularLocalRing (Localization.AtPrime (Ideal.Fiber.primeOfLiesOver p P)) :=
    IsRegularRing.isRegularLocalRing_localization _
  rw [← Polynomial.algebraMap_eq, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq R (Polynomial R) (Localization.AtPrime P)]
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime
    (Ideal.Fiber.primeOfLiesOver p P))
    (Ideal.Fiber.localizationPrimeOfLiesOverAlgEquivQuotient p P).toRingEquiv

theorem kmf2_polyasc_isRegularLocalRing_localization_atPrime_of_comap_C_eq_bot
    (D : Type u) [CommRing D] [IsDomain D]
    (Q : Ideal (Polynomial D)) [Q.IsPrime]
    (hQ0 : ∀ d : D, Polynomial.C d ∈ Q → d = 0) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  have hunder : Q.under D = ⊥ := by
    refine le_antisymm (fun d hd => ?_) bot_le
    rw [Ideal.mem_under, Polynomial.algebraMap_eq] at hd
    exact Ideal.mem_bot.mpr (hQ0 d hd)
  have h := kmf2_polyasc_isRegularLocalRing_quotient_fiber D Q
  rw [hunder, Ideal.map_bot, Ideal.map_bot] at h
  have : IsRegularLocalRing (Localization.AtPrime Q ⧸ (⊥ : Ideal (Localization.AtPrime Q))) := h
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime Q ⧸
    (⊥ : Ideal (Localization.AtPrime Q))) (RingEquiv.quotientBot (Localization.AtPrime Q))

theorem kmf2_polyasc_isRegularLocalRing_localization_atPrime_fiberPrime
    (R : Type u) [CommRing R] (P : Ideal (Polynomial R)) [P.IsPrime]
    [hPbar : (P.map (Ideal.Quotient.mk (Ideal.map Polynomial.C (P.under R)))).IsPrime] :
    IsRegularLocalRing (Localization.AtPrime
      (P.map (Ideal.Quotient.mk (Ideal.map Polynomial.C (P.under R))))) := by
  let I := Ideal.map Polynomial.C (P.under R)
  let q := P.map (Ideal.Quotient.mk I)
  let Q := Localization.AtPrime P ⧸ I.map (algebraMap (Polynomial R) (Localization.AtPrime P))
  have hIP : I ≤ P := by
    change Ideal.map Polynomial.C (P.under R) ≤ P
    rw [Ideal.map_le_iff_le_comap, ← Polynomial.algebraMap_eq]
  have hcomap : q.comap (Ideal.Quotient.mk I) = P := by
    change (P.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = P
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hIP]
  have hsub : Algebra.algebraMapSubmonoid (Polynomial R ⧸ I) P.primeCompl = q.primeCompl := by
    change P.primeCompl.map (Ideal.Quotient.mk I).toMonoidHom = q.primeCompl
    simpa only [hcomap] using!
      Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q
  have hloc : IsLocalization q.primeCompl Q := by
    rw [← hsub]
    infer_instance
  have : IsRegularLocalRing Q := kmf2_polyasc_isRegularLocalRing_quotient_fiber R P
  exact IsRegularLocalRing.of_ringEquiv (R := Q)
    (IsLocalization.algEquiv q.primeCompl Q (Localization.AtPrime q)).toRingEquiv

open scoped TensorProduct

/-- Test geometric reducedness on a family of residue fields separating
elements. After scalar extension, each coefficient of a nilpotent vanishes
in every residue field and hence already in the original algebra. -/
theorem Algebra.isGeometricallyReduced_of_dense_residueFields
    {k B : Type u} [Field k] [CommRing B] [Algebra k B] (S : Set (PrimeSpectrum B))
    (detect : ∀ b : B, (∀ s ∈ S, b ∈ s.asIdeal) → b = 0)
    (fibres : ∀ s ∈ S, Algebra.IsGeometricallyReduced k s.asIdeal.ResidueField) :
    Algebra.IsGeometricallyReduced k B := by
  rw [Algebra.isGeometricallyReduced_field_iff, isReduced_tensorProduct_comm, isReduced_iff]
  intro z hz
  let b := Module.Free.chooseBasis k (AlgebraicClosure k)
  apply (b.baseChange B).repr.injective
  rw [map_zero]
  ext i
  change (b.baseChange B).repr z i = 0
  apply detect
  intro s hs
  let K := s.asIdeal.ResidueField
  let f : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  let g := Algebra.TensorProduct.map f (AlgHom.id k (AlgebraicClosure k))
  have red : IsReduced (K ⊗[k] AlgebraicClosure k) :=
    isReduced_tensorProduct_comm.mp ((Algebra.isGeometricallyReduced_field_iff k K).mp
      (fibres s hs))
  have vanish := isNilpotent_iff_eq_zero.mp (hz.map g)
  have coeff (w : B ⊗[k] AlgebraicClosure k) :
      (b.baseChange K).repr (g w) i = f ((b.baseChange B).repr w i) := by
    induction w using TensorProduct.inductionOn with
    | tmul a c =>
      unfold g
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, map_smul]
    | add v w hv hw => simp only [map_add, add_apply, hv, hw]
  apply Ideal.algebraMap_residueField_eq_zero.mp
  change f ((b.baseChange B).repr z i) = 0
  rw [← coeff, vanish, map_zero, zero_apply]

open Stacks.FormallySmooth.SeparableTFAE

/-- Frobenius independence on a dense family of field-valued points
extends to every generic point. -/
theorem Algebra.linearIndepOn_pow_localization_atPrime_of_mem_minimalPrimes_of_dense
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
        [IsReduced B]
    (p : ℕ) (_hp : p.Prime) [ExpChar k p]
    (S : Set (PrimeSpectrum B))
    (hdense : ∀ g : B, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      (∀ t : Finset K, LinearIndepOn k _root_.id (t : Set K) → LinearIndepOn k (· ^ p) (t : Set K))
          ∧
      Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K))
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B)
    (s : Finset (Localization.AtPrime 𝔮)) (hs : LinearIndepOn k _root_.id (s : Set
        (Localization.AtPrime 𝔮))) :
    LinearIndepOn k (· ^ p) (s : Set (Localization.AtPrime 𝔮)) := by
  have geometric : Algebra.IsGeometricallyReduced k B := by
    apply Algebra.isGeometricallyReduced_of_dense_residueFields S hdense
    intro point hpoint
    obtain ⟨K, fieldK, algK, test, ⟨e⟩⟩ := hsep point hpoint
    have sep : Algebra.IsTranscendentalSeparable k K := by
      apply isTranscendentalSeparable_of_forall_linearIndepOn_pow p
      intro U hU
      apply linearIndepOn_of_finite U
      intro V hV fin
      have h := test fin.toFinset (by rw [fin.coe_toFinset]; exact hU.mono hV)
      rwa [fin.coe_toFinset] at h
    have : Algebra.IsGeometricallyReduced k K :=
      ((Algebra.isTranscendentalSeparable_of_charZero_and_tfae k K).2.out 1 3).mp sep
    exact Algebra.IsGeometricallyReduced.of_injective e e.toRingHom.injective
  let L := Localization.AtPrime 𝔮
  have localGeom : Algebra.IsGeometricallyReduced k L :=
    IsLocalization.isGeometricallyReduced (S' := L) 𝔮.primeCompl
  let : Field L := (isField_localizationAtPrime_of_minimal B 𝔮 h𝔮).toField
  exact linearIndepOn_pow_of_isReduced p
    (((Algebra.isTranscendentalSeparable_of_charZero_and_tfae k L).2.out 3 2).mp localGeom) hs

/-- The formally smooth field criterion implies independence of powers. -/
theorem Algebra.FormallySmooth.linearIndepOn_pow_of_linearIndepOn_id
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.FormallySmooth k K]
    (p : ℕ) (_hp : p.Prime) [ExpChar k p]
    (s : Finset K) (hs : LinearIndepOn k _root_.id (s : Set K)) :
    LinearIndepOn k (· ^ p) (s : Set K) := by
  refine linearIndepOn_pow_of_isReduced p ?_ hs
  exact ((Algebra.isTranscendentalSeparable_of_charZero_and_tfae k K).2.out 6 2).mp
    (inferInstance : Algebra.FormallySmooth k K)
