/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.SupportEmbedding
public import Nyll.NeukirchUchida.Positive.Rank.ClosedReduction
public import Nyll.NeukirchUchida.Positive.Rank.TwoFunctions
public import Nyll.NeukirchUchida.Positive.Rank.DivisorSlices

/-! # Reconstruction from pole sets and one residue map -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {d : ℕ}

local notation "D" => {U : ValuationSubring A // IsDivisorial (ZMod p) (U.comap (algebraMap K A))}
local notation "w" u:max =>
  (Subtype.val (divisorialEquiv (ZMod p) (ZMod p) φ u) : ValuationSubring B)

/-- At one fixed divisor, lift only the functions with nonconstant
residue, respecting pole sets. All these lifts can then be taken
to be the restrictions of a single realization. -/
theorem realization_of_support (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2 : ℕ))
    (v : D) (f : ResidueField (w v) ≃+* ResidueField v.val)
    (h : ∀ b, AperiodicResidue p (w v) b → ∃ a : A,
      (∀ u : D, b ∈ w u ↔ a ∈ u.val) ∧ MatchesReduction p f b a 0 0) :
    ∃ e : B ≃+* A, (∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ∧
      ∀ b, AperiodicResidue p (w v) b → MatchesReduction p f b (e b) 0 0 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  let _ : Algebra (ZMod p) A := ((algebraMap K A).comp (algebraMap (ZMod p) K)).toAlgebra
  let _ : Algebra (ZMod p) B := ((algebraMap L B).comp (algebraMap (ZMod p) L)).toAlgebra
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharP B p := charP_of_injective_ringHom (algebraMap (ZMod p) B).injective p
  have hl := trdeg_nat_of_iso (ZMod p) (ZMod p) φ hd
  have hv := exists_aperiodic_residue (ZMod p) p
    (divisorialEquiv (ZMod p) (ZMod p) φ v).property hl
  have ha (s : Set A) (hs : s.Finite) :
      ∃ u : D, ∀ a ∈ s, ∃ b : algebraicClosure (ZMod p) A, a - (b : A) ∈ u.val.nonunits := by
    obtain ⟨U, hu, he⟩ := closed_reduction (d := d + 1) hd hs
    exact ⟨⟨U, hu⟩, he⟩
  have hb (s : Set B) (hs : s.Finite) :
      ∃ u : D, ∀ a ∈ s, ∃ b : algebraicClosure (ZMod p) B, a - (b : B) ∈ (w u).nonunits := by
    obtain ⟨W, hw, he⟩ := closed_reduction (d := d + 1) hl hs
    obtain ⟨u, hu⟩ := (divisorialEquiv (ZMod p) (ZMod p) φ).surjective ⟨W, hw⟩
    refine ⟨u, ?_⟩
    rw [hu]
    exact he
  obtain ⟨i, hi, hf⟩ := embedding_of_support (ZMod p) (ZMod p) p (fun u : D ↦ w u) v hv
    (fun u ↦ (divisorialEquiv (ZMod p) (ZMod p) φ u).property.coatom) ha hb f h
  have hs := surjective_equal_dimension (ZMod p) (ZMod p) hd hl i
  let e := RingEquiv.ofBijective i ⟨i.injective, hs⟩
  refine ⟨e, (realization_iff_divisors (ZMod p) (ZMod p) φ e).mpr fun u ↦ ?_, hf⟩
  have hn := conjugate_proper u.property.coatom.1 e
  have hle : (w u) ≤ u.val.comap e.toRingHom := hi u
  exact hle.eq_of_not_lt (fun hlt ↦ hn
    ((divisorialEquiv (ZMod p) (ZMod p) φ u).property.coatom.2 _ hlt))

/-- A realization is equivalent to lifting the values at a single
divisor with prescribed pole sets. The algebraic closure of the
residue field can be identified in any way giving such lifts. -/
theorem realization_iff_poles_at_one (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2 : ℕ)) (v : D) :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∃ f : ResidueField (w v) ≃+* ResidueField v.val, ∀ b, AperiodicResidue p (w v) b →
        ∃ a : A, (∀ u : D, b ∈ w u ↔ a ∈ u.val) ∧ MatchesReduction p f b a 0 0 := by
  constructor
  · rintro ⟨e, he⟩
    have h := (realization_iff_divisors (ZMod p) (ZMod p) φ e).mp he
    obtain ⟨f, hf⟩ := pullback_residue_equiv e v.val (w v) (h v)
    have hm (b : B) (u : D) : b ∈ w u ↔ e b ∈ u.val := by
      rw [h u]
      exact Iff.rfl
    refine ⟨f, fun b _ ↦ ⟨e b, hm b, hm b v, fun _ ha ↦ ?_⟩⟩
    rw [pow_zero, pow_one, pow_one]
    exact (hf b ha).choose_spec
  rintro ⟨f, h⟩
  obtain ⟨e, he, _⟩ := realization_of_support p φ hd v f h
  exact ⟨e, he⟩

end Nyll.NeukirchUchida.Positive
