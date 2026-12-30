/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Transport

/-! # Arithmetic Frobenius lifts and the size of the residue field -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {U : ValuationSubring A}

local notation "R" => ResidueField (U.comap (algebraMap K A))

/-- An exponent greater than one acting on the residue extension is
at least the cardinality of the finite residue field downstairs. -/
theorem residue_size_le [Finite R] (g : U.decompositionSubgroup K) {q : ℕ}
    (hq : 1 < q) (h : ∀ z : ResidueField U, residueAction K U g z = z ^ q) :
    Nat.card R ≤ q := by
  let := Fintype.ofFinite R
  have he (x : R) : x ^ q = x := by
    apply (algebraMap R (ResidueField U)).injective
    rw [map_pow, ← h]
    exact (Horizontal.residueAction K U g).commutes x
  have hd : Fintype.card R - 1 ∣ q - 1 := by
    apply (FiniteField.forall_pow_eq_one_iff (R) _).mp
    intro x
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ x.ne_zero
    rw [← pow_succ, Nat.sub_add_cancel hq.le, he, one_mul]
  rw [Nat.card_eq_fintype_card]
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq) hd
  omega

variable [IsAlgClosure K A] (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

include k in
/-- A lift of arithmetic Frobenius for a place of the imperfect field. -/
theorem curve_frobenius_lift (hu : U ≠ ⊤) :
    ∃ g : U.decompositionSubgroup K,
      ∀ z : ResidueField U, residueAction K U g z = z ^ Nat.card R := by
  obtain ⟨p, hp, hK, -⟩ := curve_characteristic k k (ContinuousMulEquiv.refl Gal(A/K))
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  let P := perfectClosure K A
  let S := ResidueField (U.comap (algebraMap P A))
  obtain ⟨e⟩ := residue_perfection (K := K) k (p := p) hu
  have hv : U.comap (algebraMap K A) ≠ ⊤ := fun h ↦ hu (U.eq_top_of_comap_eq_top h)
  have := finite_curve_residue k _ hv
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
    (l : Type*) [Field l] [Finite l] [Algebra l L] [Algebra (RatFunc l) L]
    [IsScalarTower l (RatFunc l) L] [FunctionField l L] (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    {W : ValuationSubring B}

local notation "T" => ResidueField (W.comap (algebraMap L B))

include k l φ in
private theorem residue_size_bound (hu : U ≠ ⊤) (hw : W ≠ ⊤)
    (hd : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L) :
    Nat.card T ≤ Nat.card R := by
  obtain ⟨p, hp, hK, hL⟩ := curve_characteristic k l φ
  have hv : U.comap (algebraMap K A) ≠ ⊤ := fun h ↦ hu (U.eq_top_of_comap_eq_top h)
  have hv' : W.comap (algebraMap L B) ≠ ⊤ := fun h ↦ hw (W.eq_top_of_comap_eq_top h)
  have := finite_curve_residue k _ hv
  have := finite_curve_residue l _ hv'
  have : CharP R p := residue_charP (U.comap (algebraMap K A))
  let := Fintype.ofFinite (R)
  obtain ⟨i, -, hi⟩ := FiniteField.card (R) p
  obtain ⟨g, hg⟩ := curve_frobenius_lift (K := K) k hu
  let s : W.decompositionSubgroup L := ⟨φ g.val, (hd _).mp g.property⟩
  rw [show Nat.card R = Fintype.card R from Nat.card_eq_fintype_card] at hg ⊢
  apply residue_size_le s Fintype.one_lt_card
  rw [hi] at hg ⊢
  exact curve_frobenius k l φ hu hw hd g s rfl hg

include k l φ in
/-- The cardinality of the residue field is an invariant of the
ambient absolute group with the decomposition subgroup marked. -/
theorem curve_residue_card (hu : U ≠ ⊤) (hw : W ≠ ⊤)
    (hd : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L) :
    Nat.card R = Nat.card T := by
  refine le_antisymm (residue_size_bound l k φ.symm hw hu ?_)
    (residue_size_bound k l φ hu hw hd)
  intro s
  rw [hd, φ.apply_symm_apply]

include k l in
/-- The canonical arithmetic Frobenius coset is preserved, including
the normalization by the original residue field. -/
theorem curve_arithmetic_frobenius (hu : U ≠ ⊤) (hw : W ≠ ⊤)
    (hd : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (g : U.decompositionSubgroup K) (s : W.decompositionSubgroup L) (hs : s.val = φ g.val)
    (hg : ∀ z : ResidueField U, residueAction K U g z = z ^ Nat.card R) :
    ∀ z : ResidueField W, residueAction L W s z = z ^ Nat.card T := by
  obtain ⟨p, hp, hK, hL⟩ := curve_characteristic k l φ
  have hv : U.comap (algebraMap K A) ≠ ⊤ := fun h ↦ hu (U.eq_top_of_comap_eq_top h)
  have := finite_curve_residue k _ hv
  have : CharP R p := residue_charP (U.comap (algebraMap K A))
  let := Fintype.ofFinite (R)
  obtain ⟨i, -, hi⟩ := FiniteField.card (R) p
  rw [← curve_residue_card k l φ hu hw hd]
  rw [Nat.card_eq_fintype_card, hi] at hg ⊢
  exact curve_frobenius k l φ hu hw hd g s hs hg

end Nyll.NeukirchUchida.Positive
