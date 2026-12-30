/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FiniteResidueTests
public import Nyll.NeukirchUchida.Positive.Rank.PairInterpolation
public import Nyll.NeukirchUchida.Positive.Rank.RelativePoles

/-! # Recovering field isomorphisms from pole sets and pairs of residue values -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}

local notation "w" u:max => (Subtype.val (divisorialEquiv k l φ u) : ValuationSubring B)

/-- In dimension at least two, two residue values at a time suffice
when the representative has the prescribed pole set on all divisors.
There is no bound on the orders of the poles or on the extension
containing the representative. -/
theorem realization_iff_poles_and_pairs (hd : 1 < Algebra.trdeg k K) :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∃ r : ∀ u : Divs k K A, ResidueField (w u) ≃+* ResidueField u.val,
        ∀ (b : B) (u v : Divs k K A), ∃ x : A,
          (∀ z : Divs k K A, x ∈ z.val ↔ b ∈ w z) ∧
          AgreesAt k l φ r b x u ∧ AgreesAt k l φ r b x v := by
  constructor
  · rintro ⟨e, he⟩
    have hf := (realization_iff_divisors k l φ e).mp he
    choose r hr using fun u ↦ pullback_residue_equiv e u.val (w u) (hf u)
    refine ⟨r, fun b u v ↦ ⟨e b, fun z ↦ ?_, hr u b, hr v b⟩⟩
    rw [hf z]
    exact Iff.rfl
  rintro ⟨r, hr⟩
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine (realization_iff_pair_interpolation k l φ hd).mpr ⟨r, fun b ↦ ?_⟩
  obtain ⟨U, hu, -⟩ := integral_divisor_above (K := K) (A := A) k _ Set.finite_empty
  let z : Divs k K A := ⟨U, hu⟩
  obtain ⟨t, ht, -⟩ := hr b z z
  refine ⟨t, fun u v ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := hr b u v
  refine ⟨x, isAlgebraic_of_poles (K := K) k ?_, hx'⟩
  intro V hv hV
  exact (hx ⟨V, hv⟩).mpr ((ht ⟨V, hv⟩).mp hV)

end Nyll.NeukirchUchida.Positive
