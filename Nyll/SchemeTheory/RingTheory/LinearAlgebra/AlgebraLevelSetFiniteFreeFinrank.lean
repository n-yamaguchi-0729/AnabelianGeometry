/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Polynomial level sets and their bases

Coordinate level sets of a flat polynomial algebra are finite and free with the prescribed
finrank.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Polynomial.Proofs
namespace Algebra_levelSet_finite_free_finrank_of_flat_polynomial

universe u

open _root_.Polynomial
open scoped TensorProduct

namespace U4b

section Identification

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
  [Algebra R[X] A] [IsScalarTower R R[X] A]
  (S : Type u) [CommRing S] [Algebra R S] [Algebra R[X] S] [IsScalarTower R R[X] S]
  (f : A) (s : S) (hf : algebraMap R[X] A X = f) (hs : algebraMap R[X] S X = s)

/-- The relation identifying the two images of the polynomial variable. -/
abbrev lsIdeal : Ideal (S ⊗[R] A) := Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}

/-- Extend the balancing ring from the coefficients to the polynomial ring. -/
noncomputable def fwd : S ⊗[R] A →ₐ[S] S ⊗[R[X]] A :=
  Algebra.TensorProduct.mapOfCompatibleSMul R[X] R S S A

@[scoped simp] theorem fwd_tmul (x : S) (a : A) : fwd R A S (x ⊗ₜ[R] a) = x ⊗ₜ[R[X]] a := by
  rfl

include hf hs in
theorem fwd_rel : fwd R A S ((1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)) = 0 := by
  rw [map_sub, sub_eq_zero, fwd_tmul, fwd_tmul, ← hf, ← hs]
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul X).symm

/-- The coefficient-linear map induced by the second factor. -/
noncomputable def bwdA₀ : A →ₐ[R] (S ⊗[R] A ⧸ lsIdeal R A S f s) :=
  (IsScalarTower.toAlgHom R (S ⊗[R] A) _).comp Algebra.TensorProduct.includeRight

omit [Algebra R[X] A] [IsScalarTower R R[X] A] [Algebra R[X] S] [IsScalarTower R R[X] S] in
@[scoped simp] theorem bwdA₀_apply (a : A) :
    bwdA₀ R A S f s a = Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) := rfl
include hf hs in
theorem bwdA₀_comp :
    (bwdA₀ R A S f s).comp (IsScalarTower.toAlgHom R R[X] A) =
      IsScalarTower.toAlgHom R R[X] (S ⊗[R] A ⧸ lsIdeal R A S f s) := by
  apply Polynomial.algHom_ext
  change Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] algebraMap R[X] A X) =
    Ideal.Quotient.mk _ (algebraMap R[X] S X ⊗ₜ[R] (1 : A))
  rw [hf, hs, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton_self _

/-- The quotient relation makes the second inclusion polynomial-linear. -/
noncomputable def bwdA : A →ₐ[R[X]] (S ⊗[R] A ⧸ lsIdeal R A S f s) :=
  { toRingHom := (bwdA₀ R A S f s).toRingHom
    commutes' := fun p => DFunLike.congr_fun (bwdA₀_comp R A S f s hf hs) p }

@[scoped simp] theorem bwdA_apply (a : A) :
    bwdA R A S f s hf hs a = Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) := rfl

/-- Evaluation of balanced tensors in the relation quotient. -/
noncomputable def bwd : S ⊗[R[X]] A →ₐ[S] (S ⊗[R] A ⧸ lsIdeal R A S f s) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (bwdA R A S f s hf hs)
    (fun _ _ => Commute.all _ _)

@[scoped simp] theorem bwd_tmul (x : S) (a : A) :
    bwd R A S f s hf hs (x ⊗ₜ[R[X]] a) = Ideal.Quotient.mk _ (x ⊗ₜ[R] a) := by
  rw [bwd, Algebra.TensorProduct.lift_tmul, bwdA_apply]
  change Ideal.Quotient.mk _ (x ⊗ₜ[R] (1 : A)) * Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) = _
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

include hf hs in
theorem relationKer : lsIdeal R A S f s = RingHom.ker (fwd R A S).toRingHom := by
  have factor : (bwd R A S f s hf hs).comp (fwd R A S) =
      Ideal.Quotient.mkₐ S (lsIdeal R A S f s) := by
    apply Algebra.TensorProduct.ext'
    intro x a
    rw [AlgHom.comp_apply, fwd_tmul, bwd_tmul, Ideal.Quotient.mkₐ_eq_mk]
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr (fwd_rel R A S f s hf hs)) ?_
  intro z hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Ideal.Quotient.mkₐ_eq_mk S, ← factor, AlgHom.comp_apply]
  change fwd R A S z = 0 at hz
  rw [hz, map_zero]

/-- The first isomorphism theorem for the change of balancing ring. -/
noncomputable def levelSetEquiv : (S ⊗[R] A ⧸ lsIdeal R A S f s) ≃ₐ[S] S ⊗[R[X]] A :=
  (Ideal.quotientEquivAlgOfEq S (relationKer R A S f s hf hs)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := fwd R A S)
      (Algebra.TensorProduct.mapOfCompatibleSMul_surjective R[X] R S S A))

/-- The induced morphism of the level set. -/
noncomputable def fwdQ : (S ⊗[R] A ⧸ lsIdeal R A S f s) →ₐ[S] S ⊗[R[X]] A :=
  (levelSetEquiv R A S f s hf hs).toAlgHom

@[scoped simp] theorem fwdQ_mk (t : S ⊗[R] A) :
    fwdQ R A S f s hf hs (Ideal.Quotient.mk _ t) = fwd R A S t := rfl

end Identification

theorem main
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (f : A) (d : ℕ)
    (hfin : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Finite)
    (hflat : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Flat)
    (hrank : ∀ (L : Type u) [Field L] [Algebra R L] (x : L),
      Module.finrank L (L ⊗[R] A ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : A)}) = d)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S) :
    Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
      Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
      Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) = d := by
  let : Algebra R[X] A := (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.toAlgebra
  let : Algebra R[X] S := (Polynomial.aeval s : R[X] →ₐ[R] S).toRingHom.toAlgebra
  have : IsScalarTower R R[X] A := IsScalarTower.of_algebraMap_eq fun x =>
    ((Polynomial.aeval f : R[X] →ₐ[R] A).commutes x).symm
  have : IsScalarTower R R[X] S := IsScalarTower.of_algebraMap_eq fun x =>
    ((Polynomial.aeval s : R[X] →ₐ[R] S).commutes x).symm
  have : Module.Finite R[X] A := hfin
  have : Module.Flat R[X] A := hflat
  have : Subsingleton (MaximalSpectrum S) := by
    constructor
    intro p q
    exact MaximalSpectrum.ext ((IsLocalRing.eq_maximalIdeal p.isMaximal).trans
      (IsLocalRing.eq_maximalIdeal q.isMaximal).symm)
  have hf : algebraMap R[X] A X = f := Polynomial.aeval_X f
  have hs : algebraMap R[X] S X = s := Polynomial.aeval_X s
  obtain ⟨basis⟩ := Module.nonempty_basis_of_flat_of_finrank_eq S (S ⊗[R[X]] A) d fun p => by
    let L := S ⧸ p.asIdeal
    have : p.asIdeal.IsMaximal := p.isMaximal
    let : Field L := Ideal.Quotient.field p.asIdeal
    let t := algebraMap R[X] L X
    let e := levelSetEquiv R A L f t hf rfl
    exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R[X] S L L A).finrank_eq.trans
      (e.toLinearEquiv.symm.finrank_eq.trans (hrank L t))
  let b := basis.map (levelSetEquiv R A S f s hf hs).toLinearEquiv.symm
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b,
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin d)⟩

end U4b

open _root_.Polynomial in
open scoped TensorProduct in
theorem _root_.Algebra.levelSet_finite_free_finrank_of_flat_polynomial
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (f : A) (d : ℕ)
    (hfin : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Finite)
    (hflat : (Polynomial.aeval f : R[X] →ₐ[R] A).toRingHom.Flat)
    (hrank : ∀ (L : Type u) [Field L] [Algebra R L] (x : L),
      Module.finrank L (L ⊗[R] A ⧸ Ideal.span {(1 : L) ⊗ₜ[R] f - x ⊗ₜ[R] (1 : A)}) = d) :
    ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
      Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) = d :=
  fun S _ _ _ s => U4b.main R A f d hfin hflat hrank S s
end Algebra_levelSet_finite_free_finrank_of_flat_polynomial
end AlgebraicCurves.Foundations.Polynomial.Proofs
end ProofImplementation
