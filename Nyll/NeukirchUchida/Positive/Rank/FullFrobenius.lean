/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FullCorrespondence
public import Nyll.NeukirchUchida.Positive.Curve.Frobenius

/-! # Arithmetic Frobenius and residue cardinalities at full rank -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {U : ValuationSubring A}

local notation "R" => ResidueField (U.comap (algebraMap K A))

/-- Finite residue gives a nontrivial valuation over an infinite field. -/
theorem proper_of_finite_residue [Infinite K] [Finite R] : U ≠ ⊤ := by
  intro he
  let V := U.comap (algebraMap K A)
  have h (x : K) : x ∈ V := by
    change algebraMap K A x ∈ U
    rw [he]
    exact ValuationSubring.mem_top _
  let j := (residue V).comp ((RingHom.id K).codRestrict V h)
  have : Finite K := Finite.of_injective j j.injective
  exact not_finite K

variable [IsAlgClosure K A] {p : ℕ} [Fact p.Prime] [CharP K p]

include p in
/-- A lift of the prime-field arithmetic Frobenius to the power
corresponding to the size of the residue of the original field. -/
theorem finite_residue_lift [Finite R] :
    ∃ g : U.decompositionSubgroup K,
      ∀ z : ResidueField U, residueAction K U g z = z ^ Nat.card R := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  let P := perfectClosure K A
  let S := ResidueField (U.comap (algebraMap P A))
  obtain ⟨e⟩ := residue_perfection_of_finite (K := K) (p := p) (U := U)
  have : Finite S := Finite.of_surjective e e.surjective
  let := Fintype.ofFinite S
  have := Horizontal.isAlgClosure_residueField P U
  obtain ⟨g, hg⟩ := Horizontal.residueAction_surjective P U
    (FiniteField.frobeniusAlgEquivOfAlgebraic S (ResidueField U))
  let t : U.decompositionSubgroup K := ⟨perfectionGalois K A g.val, g.property⟩
  refine ⟨t, fun z ↦ ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  have h : Horizontal.residueAction P U g z = z ^ Fintype.card S := by
    rw [hg, FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
  obtain ⟨a, rfl⟩ := residue_surjective z
  change t • residue U a = _
  rw [Horizontal.residueAction_apply] at h
  rw [← ResidueField.residue_smul]
  exact h

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]
    [Infinite K] [Infinite L] {W : ValuationSubring B}
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {d : ℕ}

local notation "T" => ResidueField (W.comap (algebraMap L B))

include l in
private theorem full_size_bound (hd : Algebra.trdeg k K = d)
    (hu : ValueRankAtLeast K d U) (hw : ValueRankAtLeast L d W)
    (h : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L) :
    Nat.card T ≤ Nat.card R := by
  obtain ⟨r, hr, hK, hL⟩ := common_prime_of_iso k l φ
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hw
  have : Finite R := finite_residue_of_full_values k hx hd.le
  have : Finite T := finite_residue_of_full_values l hy (trdeg_nat_of_iso k l φ hd).le
  have : CharP R r := residue_charP (U.comap (algebraMap K A))
  let := Fintype.ofFinite (R)
  obtain ⟨i, -, hi⟩ := FiniteField.card (R) r
  obtain ⟨g, hg⟩ := finite_residue_lift (U := U) (K := K) (p := r)
  let s : W.decompositionSubgroup L := ⟨φ g.val, (h _).mp g.property⟩
  rw [show Nat.card R = Fintype.card R from Nat.card_eq_fintype_card] at hg ⊢
  apply residue_size_le s Fintype.one_lt_card
  rw [hi] at hg ⊢
  exact full_residue_action k φ (proper_of_finite_residue (K := K)) hx hd
    (fun t ↦ (h _).mp t.property) g i hg

include l φ in
/-- Matching full-rank decomposition groups determines the absolute
size of the residue field on the original base. -/
theorem full_residue_card (hd : Algebra.trdeg k K = d)
    (hu : ValueRankAtLeast K d U) (hw : ValueRankAtLeast L d W)
    (h : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L) :
    Nat.card R = Nat.card T := by
  refine le_antisymm (full_size_bound l k φ.symm (trdeg_nat_of_iso k l φ hd) hw hu ?_)
    (full_size_bound k l φ hd hu hw h)
  intro t
  rw [h, φ.apply_symm_apply]

include l in
/-- The matching identifies the canonical cosets of arithmetic
Frobenius, with no choice of a residue field isomorphism. -/
theorem full_arithmetic_frobenius (hd : Algebra.trdeg k K = d)
    (hu : ValueRankAtLeast K d U) (hw : ValueRankAtLeast L d W)
    (h : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (g : U.decompositionSubgroup K) (s : W.decompositionSubgroup L) (hs : s.val = φ g.val)
    (hg : ∀ z : ResidueField U, residueAction K U g z = z ^ Nat.card R) :
    ∀ z : ResidueField W, residueAction L W s z = z ^ Nat.card T := by
  obtain ⟨r, hr, hK, hL⟩ := common_prime_of_iso k l φ
  rw [← full_residue_card k l φ hd hu hw h]
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hw
  have : Finite R := finite_residue_of_full_values k hx hd.le
  have : Finite T := finite_residue_of_full_values l hy (trdeg_nat_of_iso k l φ hd).le
  have : CharP R r := residue_charP (U.comap (algebraMap K A))
  let := Fintype.ofFinite (R)
  obtain ⟨i, -, hi⟩ := FiniteField.card (R) r
  rw [Nat.card_eq_fintype_card, hi] at hg ⊢
  rw [show s = ⟨φ g.val, (h _).mp g.property⟩ from Subtype.ext hs]
  exact full_residue_action k φ (proper_of_finite_residue (K := K)) hx hd
    (fun t ↦ (h _).mp t.property) g i hg

end Nyll.NeukirchUchida.Positive
