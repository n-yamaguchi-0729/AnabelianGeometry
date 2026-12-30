/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ProfileEmbeddings

/-! # Cofinal interpolation with independent Frobenius shifts -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B
local notation "I" => FiniteGaloisIntermediateField K S
local notation "J" => FiniteGaloisIntermediateField L T
local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}
local notation "w" u:max => (Subtype.val (divisorialEquiv k l φ u) : ValuationSubring B)

variable (p : ℕ) (f : ∀ u : Divs k K A,
      ResidueField (divisorialEquiv k l φ u).val ≃+* ResidueField u.val)

variable [Fact p.Prime] [CharP K p] [CharP L p] {d : ℕ}
    (hd : Algebra.trdeg k K = ↑(d + 2 : ℕ))
    (hf : ∀ u : Divs k K A, RealizesResidue φ u.val (divisorialEquiv k l φ u).val (f u))

include hd hf in
/-- A realization yields the interpolation data on every matched
pair. The exponent used for descent at the given finite level shifts
the Frobenius powers at all divisors by the same amount. -/
theorem level_profiles_of_realization {e : B ≃+* A}
    (he : ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)))
    (E : I) (D : J)
    (m : Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ) E D) :
    LiftsResiduesAtLevel k l φ p f E D := by
  choose r hr using fun u : Divs k K A ↦ pullback_residue_equiv e u.val (w u)
    ((realization_iff_divisors k l φ e).mp he u)
  have hx (u : Divs k K A) : ∃ i j : ℕ, ∀ z, f u z ^ p ^ i = r u z ^ p ^ j :=
    divisor_residue_orbit k l φ p hd f hf he u (hr u)
  choose a b hab using hx
  let i := e.toRingHom.comp (sepLevelMap D)
  have hs (x : D) (g : Gal(A/K)) (hg : φ g (sepLevelMap D x) = sepLevelMap D x) :
      g (i x) = i x := (realization_iff_stabilizers k φ e).mp he g _ hg
  obtain ⟨n, j, hb, hj⟩ := matched_power_over_base l φ m i hs
  have : CharP E p := charP_of_injective_ringHom (algebraMap K E).injective p
  have hE (x : D) : sepLevelMap E (j x) = e (sepLevelMap D x) ^ p ^ n := by
    change sepLevelMap E (j x) = i x ^ p ^ n
    rw [hj, ringExpChar.eq E p]
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (expChar_pos E p).ne'⟩
  refine ⟨fun u ↦ a u + n, b, fun x ↦ ⟨j x, ?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact hb y
  intro u hu
  have ht : e (sepLevelMap D x) ∈ u.val :=
    Horizontal.mem_of_pow_mem u.val (show e (sepLevelMap D x) ^ p ^ n ∈ u.val by
      rw [← hE]; exact hu)
  obtain ⟨hw, hy⟩ := hr u _ ht
  have hz : residue u.val ⟨sepLevelMap E (j x), hu⟩ =
      residue u.val ⟨e (sepLevelMap D x), ht⟩ ^ p ^ n := by
    rw [← map_pow]
    exact congrArg (residue u.val) (Subtype.ext (hE x))
  refine ⟨hw, ?_⟩
  rw [pow_add, pow_mul, hab, hy, hz, pow_right_comm]

include hd hf in
/-- The finite-level interpolation data suffice even when both
the levels on the first side and all Frobenius shifts are chosen
independently for each test. Only cofinality on the second side
is required. -/
theorem realization_iff_cofinal_profiles :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ C : J, ∃ D ≥ C, ∃ E : I, LiftsResiduesAtLevel k l φ p f E D := by
  constructor
  · rintro ⟨e, he⟩ D
    obtain ⟨E, hm⟩ := exists_match (onSeparables φ).symm D
    exact ⟨D, le_rfl, E, level_profiles_of_realization k l φ p f hd hf he E D hm.symm⟩
  intro h
  apply (realization_iff_separable_embeddings k l φ).mpr
  intro C
  obtain ⟨D, hD, E, hE⟩ := h C
  exact ⟨D, hD, separable_embedding_of_profiles k l φ p f E D hE⟩

end Nyll.NeukirchUchida.Positive
