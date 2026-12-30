/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.StableLimit
public import Nyll.NeukirchUchida.Positive.Rank.RadicalAtLevel
public import Nyll.NeukirchUchida.Horizontal.Prolongation

/-! # A place of the closure stabilized by transported decomposition -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter Horizontal IsLocalRing

universe u

variable {K A : Type u} {L B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {U : ValuationSubring A} {p q ℓ : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    [hℓ : Fact ℓ.Prime] [CharP K p] [CharP L q] {ζ : K} {ξ : L}

local notation "I" => FiniteGaloisIntermediateField L (separableClosure L B)

private theorem stable_limit_units [Finite (ResidueField (U.comap (algebraMap K A)))]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ) (h₁ : ℓ ≠ p) (h₂ : ℓ ≠ q)
    (hξ : IsPrimitiveRoot ξ ℓ)
    (V : I → ValuationSubring B) {f : Ultrafilter I} (hf : (f : Filter I) ≤ atTop)
    (hV : ∀ C, Finite (ResidueField ((V C).comap (sepLevelMap C))) ∧
      ∀ g : U.decompositionSubgroup K, (separableGalois L B (φ g.val)).restrictNormal C ∈
        ((V C).comap (sepLevelMap C)).decompositionSubgroup L) :
    FixesUnitRadicals φ U ℓ ((limitRing f V).comap (algebraMap L B)) := by
  have : CharP B q := charP_of_injective_ringHom (algebraMap L B).injective q
  have := neZero_cast B ((Nat.coprime_primes hq.out hℓ.out).mpr h₂.symm)
  intro a ha y hy g hg
  by_contra hm
  have hz (r : Gal(B/L)) : r (y ^ ℓ) = y ^ ℓ := by rw [hy, AlgEquiv.commutes]
  obtain ⟨s, t, m, x, hx, hs, hn, ht, ht'⟩ := cyclotomic_witness φ ho h₁ hξ hz g hg hm
  rw [limit_comap] at ha
  obtain ⟨C, ha', ⟨n, b, hb⟩, ⟨j, c, hc⟩⟩ := ((limit_unit ha).and
    (((eventually_at_level (L := L) q x).and (eventually_at_level (L := L) q y)).filter_mono
      hf)).exists
  have hu : (V C).valuation y = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hℓ.out.ne_zero).mp
    rw [← map_pow, hy]
    exact ((V C).valuation_comap_isEquiv (algebraMap L B)).eq_one_iff_eq_one.mpr
      ha'
  have : Finite (ResidueField ((V C).comap (sepLevelMap C))) := (hV C).1
  exact ht' (radical_test_at_level (sepLevelMap C) hξ (φ s.val) (φ t.val)
    ⟨_, (hV C).2 s⟩ ⟨_, (hV C).2 t⟩ (sepLevelMap_action C _) (sepLevelMap_action C _)
    hx hu hs hn ht hz hb hc)

variable (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    {d : ℕ} {x : Fin d → Kˣ}

include l in
/-- The image of the decomposition group at a full-rank valuation
stabilizes a prolongation of the unique target valuation. Its
restriction to the base again has full rank and finite residue. -/
theorem stable_full_valuation (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ)
    (h₁ : ℓ ≠ p) (h₂ : ℓ ≠ q) (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    (hx : ValueIndependent (U.comap (algebraMap K A)) x) (hd : Algebra.trdeg k K = d) :
    ∃ W : ValuationSubring B,
      (∀ g : U.decompositionSubgroup K, φ g.val ∈ W.decompositionSubgroup L) ∧
      FixesUnitRadicals φ U ℓ (W.comap (algebraMap L B)) ∧
      Finite (ResidueField (W.comap (algebraMap L B))) ∧
      Nonempty (ValueBasis (W.comap (algebraMap L B)) d) := by
  have h (C : I) : ∃ V : ValuationSubring B, Finite (ResidueField (V.comap (sepLevelMap C))) ∧
      ∀ g : U.decompositionSubgroup K, (separableGalois L B (φ g.val)).restrictNormal C ∈
        (V.comap (sepLevelMap C)).decompositionSubgroup L := by
    obtain ⟨R, hR⟩ := stable_full_level (U := U) k l φ ho h₁ h₂ hζ hξ hx hd C
    let _ : Algebra C B := (sepLevelMap C).toAlgebra
    obtain ⟨V, hv⟩ := prolong (A := B) R
    change V.comap (sepLevelMap C) = R at hv
    exact ⟨V, by rw [hv]; exact hR⟩
  choose V hV using h
  let f := Ultrafilter.of (atTop : Filter I)
  have hf : (f : Filter I) ≤ atTop := Ultrafilter.of_le _
  have : Finite (ResidueField (U.comap (algebraMap K A))) :=
    finite_residue_of_full_values k hx hd.le
  have hu := stable_limit_units φ ho h₁ h₂ hξ V hf hV
  refine ⟨limitRing f V, fun g ↦ stable_limit_decomposition q V hf (φ g.val)
    (fun C ↦ (hV C).2 g), hu, ?_⟩
  have := neZero_cast K ((Nat.coprime_primes hp.out hℓ.out).mpr h₁.symm)
  have he : Algebra.trdeg l L = d := by
    have ht := trdeg_eq_of_iso k l φ
    rw [hd, Cardinal.lift_natCast] at ht
    exact Cardinal.lift_inj.mp (ht.symm.trans (Cardinal.lift_natCast d).symm)
  obtain ⟨b⟩ := full_value_basis k hx hd.le
  obtain ⟨_, hb⟩ := basis_values b
  exact hu.full_rank l hζ hξ (hb ℓ) he.le

end Nyll.NeukirchUchida.Positive
