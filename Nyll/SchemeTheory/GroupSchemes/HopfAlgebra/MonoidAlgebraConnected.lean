/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Group-algebra characters over connected coefficient rings

Contraction in one factor of the coproduct projects a group-like element
onto a coordinate line and simultaneously multiplies it by the corresponding
coefficient. A nonzero coefficient is therefore a nonzero idempotent.
-/

@[expose] public section

noncomputable section

universe u

namespace SchemeTheory.HopfGroupLike.CharacterLattice

/-- A connected prime spectrum leaves only zero and one as idempotent coefficients. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem {R : Type u} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  let S : Set (PrimeSpectrum R) := PrimeSpectrum.basicOpen e
  have cl : IsClopen S := PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  have unique := PrimeSpectrum.existsUnique_idempotent_basicOpen_eq_of_isClopen cl
  have choose (a : R) (ha : IsIdempotentElem a) (eq : S = PrimeSpectrum.basicOpen a) : e = a :=
    unique.unique ⟨he, rfl⟩ ⟨ha, eq⟩
  exact (isClopen_iff.mp cl).imp
    (fun h => choose 0 IsIdempotentElem.zero (by rw [PrimeSpectrum.basicOpen_zero, h]; rfl))
    (fun h => choose 1 IsIdempotentElem.one (by rw [PrimeSpectrum.basicOpen_one, h]; rfl))

end SchemeTheory.HopfGroupLike.CharacterLattice

namespace AddMonoidAlgebra

open Coalgebra
open scoped TensorProduct

variable {R M G H : Type*} [CommRing R]

private def slice (m : M) : R[M] ⊗[R] R[M] →ₗ[R] R[M] :=
  (TensorProduct.lid R R[M]).toLinearMap.comp
    (((FunLike.evalLinearMap R (M →₀ R) m).comp (coeffLinearEquiv R).toLinearMap).rTensor R[M])

private theorem slice_tmul (m : M) (x y : R[M]) :
    slice m (x ⊗ₜ[R] y) = x.coeff m • y := rfl

private theorem slice_diagonal (m : M) (x : R[M]) :
    slice m (comul (R := R) x) = (lsingle m : R →ₗ[R] R[M]) (x.coeff m) := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, coeff_zero, zero_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, coeff_add, add_apply, map_add]
  | single n r =>
    rw [comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      lsingle_apply, lsingle_apply, slice_tmul, coeff_single, coeff_single]
    by_cases h : n = m
    · subst n
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, one_smul, lsingle_apply]
    · rw [Finsupp.single_eq_of_ne' h, Finsupp.single_eq_of_ne' h, zero_smul, map_zero]

/-- If the coefficient ring has no nontrivial idempotents, every group-like element
of its additive monoid algebra is one of the original basis elements. -/
theorem isGroupLikeElem_iff_mem_range_single_one_of_idempotents [Nontrivial R]
    (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) {x : R[M]} :
    IsGroupLikeElem R x ↔ x ∈ Set.range (single · 1) := by
  classical
  constructor
  · intro hx
    obtain ⟨m, nonzero⟩ : ∃ m : M, x.coeff m ≠ 0 := by
      by_contra! vanish
      exact hx.ne_zero (coeff_injective (Finsupp.ext fun n => vanish n))
    have line : x.coeff m • x = single m (x.coeff m) :=
      (slice_tmul m x x).symm.trans
        ((congrArg (slice m) hx.comul_eq_tmul_self.symm).trans (slice_diagonal m x))
    have idem : IsIdempotentElem (x.coeff m) := by
      have h := congrArg (fun z : R[M] => z.coeff m) line
      change x.coeff m * x.coeff m = x.coeff m
      simpa only [coeff_smul_apply, smul_eq_mul, coeff_single,
        Finsupp.single_eq_same] using h
    rw [(hidem _ idem).resolve_left nonzero, one_smul] at line
    exact ⟨m, line.symm⟩
  · rintro ⟨m, rfl⟩
    exact isGroupLikeElem_single_one m

/-- Over a nontrivial connected coefficient ring, the group-like elements are
exactly the basis elements with coefficient one. -/
theorem isGroupLikeElem_iff_mem_range_single_one_of_connected [Nontrivial R]
    [ConnectedSpace (PrimeSpectrum R)] {x : R[M]} :
    IsGroupLikeElem R x ↔ x ∈ Set.range (single · 1) :=
  isGroupLikeElem_iff_mem_range_single_one_of_idempotents
    (fun _ he =>
      SchemeTheory.HopfGroupLike.CharacterLattice.eq_zero_or_eq_one_of_isIdempotentElem he)

section AddGroup

variable [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] [AddGroup G] [AddGroup H]

/-- A map is determined by its values on the group basis. Connectedness
ensures that these values again belong to the basis. -/
def mapDomainBialgHomEquivOfConnected : (G →+ H) ≃ (R[G] →ₐc[R] R[H]) := by
  classical
  refine Equiv.ofBijective (mapDomainBialgHom R) ⟨?_, ?_⟩
  · intro a b hab
    ext x
    apply single_left_injective (R := R) one_ne_zero
    have eq := congrArg (fun F : R[G] →ₐc[R] R[H] => F (single x 1)) hab
    simpa only [mapDomainBialgHom_single] using eq
  · intro F
    have basis (x : G) : ∃ y : H, single y 1 = F (single x 1) :=
      isGroupLikeElem_iff_mem_range_single_one_of_connected.mp
        ((isGroupLikeElem_single_one x).map F)
    choose a ha using basis
    have add (x y : G) : a (x + y) = a x + a y := by
      apply single_left_injective (R := R) one_ne_zero
      have prod := map_mul F (single x 1) (single y 1)
      simp only [← ha x, ← ha y, single_mul_single, one_mul] at prod
      exact (ha _).trans prod
    refine ⟨AddMonoidHom.mk' a add, ?_⟩
    ext x : 1
    · rw [mapDomainBialgHom_single]
      exact ha x
    · ext

end AddGroup

/-- On a domain the connected-ring equivalence is the existing Mathlib equivalence,
including its uniquely determined inverse. -/
theorem mapDomainBialgHomEquivOfConnected_eq [IsDomain R] [AddGroup G] [AddGroup H] :
    (mapDomainBialgHomEquivOfConnected (R := R) (G := G) (H := H)) =
      mapDomainBialgHomEquiv (R := R) := by
  apply Equiv.ext
  intro f
  rfl

end AddMonoidAlgebra
