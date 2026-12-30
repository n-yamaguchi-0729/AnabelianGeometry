/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Compact
public import Nyll.NeukirchUchida.Positive.Tame.Pair
public import Nyll.NeukirchUchida.Positive.Tame.ConstantAction

/-! # Expanding conjugators at valuations with finite constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic IsLocalRing
open scoped Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {U : ValuationSubring A}

local notation "R₀" => ResidueField (U.comap (algebraMap K A))

/-- When the residue field has finite constants, a nonidentity
ℓ-primary inertia element admits an expanding conjugator in its
decomposition group. The value group can have arbitrary rank. -/
theorem exists_pair_galois [IsGalois K A] (k : Type*) [Field k] [Finite k]
    [Algebra k R₀] [Finite (algebraicClosure k R₀)] [CharP k p] (hne : ℓ ≠ p)
    (t : U.decompositionSubgroup K) (ht : t ∈ U.inertiaSubgroup K)
    (hℓ : IsPElement ℓ t.val) (hn : t.val ≠ 1) :
    ∃ (s : U.decompositionSubgroup K) (q : ℕ), PowerPair ℓ s.val t.val q := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := Horizontal.isAlgClosure_residueField K U
  let S := ResidueField U
  let := ((algebraMap R₀ S).comp (algebraMap k R₀)).toAlgebra
  have : IsScalarTower k R₀ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharP S p := charP_of_injective_ringHom (algebraMap k S).injective p
  obtain ⟨r, q, hq, he, hr⟩ := normalized_frobenius (k := k) (R := R₀) (S := S) hne
  obtain ⟨g, hg⟩ := Horizontal.residueAction_surjective K U r
  have h (n : ℕ) (z : ResidueField U) (hz : z ^ ℓ ^ n = 1) :
      Horizontal.residueAction K U g z = z ^ q := by rw [hg, hr n z hz]
  obtain ⟨s, -, hs⟩ := correct_conjugator hne g ⟨t, ht⟩ hℓ h
  exact ⟨s, q, hℓ, hn, hq, he, hs⟩

end Nyll.NeukirchUchida.Positive
