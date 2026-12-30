/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MatchedInterpolation
public import Nyll.NeukirchUchida.Positive.Rank.PointedProfiles

/-! # Embeddings from separate finite-level lifts of residue values -/

@[expose] public section

noncomputable section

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

/-- Interpolation using only maps between the residue closures.
Frobenius shifts may vary with the lifted divisor and the pair of
finite levels, but are fixed before choosing the function. -/
def LiftsResiduesAtLevel (E : I) (D : J) : Prop :=
  ∃ i j : Divs k K A → ℕ, ∀ b : D, ∃ a : E,
    (b ∈ (algebraMap L D).range → a ∈ (algebraMap K E).range) ∧
    ∀ u : Divs k K A, ∀ ha : sepLevelMap E a ∈ u.val, ∃ hb : sepLevelMap D b ∈ w u,
      f u (residue (w u) ⟨sepLevelMap D b, hb⟩) ^ p ^ i u =
        residue u.val ⟨sepLevelMap E a, ha⟩ ^ p ^ j u

variable [Fact p.Prime] [CharP K p]

/-- Interpolation of separate functions, with no compatibility
conditions between their lifts, implies the embedding test on the
same finite level. -/
theorem separable_embedding_of_profiles (E : I) (D : J)
    (h : LiftsResiduesAtLevel k l φ p f E D) :
    ∃ i : D →+* A, ∀ (x : D) (g : Gal(A/K)), φ g (sepLevelMap D x) = sepLevelMap D x →
      g (i x) = i x := by
  obtain ⟨m, n, h⟩ := h
  choose a ha he using h
  choose r hr using fun u ↦ adjust_residue k l φ p f u (m u) (n u)
  let U := fun u : Divs k K A ↦ u.val
  let W := fun u : Divs k K A ↦ (w u).comap (sepLevelMap D)
  let t (u) : W u →+* w u :=
    ((sepLevelMap D).comp (W u).subtype).codRestrict (w u) (fun x ↦ x.property)
  let R := fun u ↦ (r u).toRingHom.comp ((residue (w u)).comp (t u))
  have ht (s : Set A) (hs : s.Finite) : ∃ u, s ⊆ U u := by
    obtain ⟨V, hv, hV⟩ := integral_divisor_above (K := K) k s hs
    exact ⟨⟨V, hv⟩, hV⟩
  let b := fun x ↦ sepLevelMap E (a x)
  have hR (x : D) (u) (hx : b x ∈ U u) :
      ∃ h' : x ∈ W u, R u ⟨x, h'⟩ = residue (U u) ⟨b x, hx⟩ := by
    obtain ⟨h', he'⟩ := he x u hx
    have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
    have : CharP (ResidueField (U u)) p := residue_charP _
    refine ⟨h', iterateFrobenius_inj _ p (n u) ?_⟩
    exact (hr u _).symm.trans he'
  obtain ⟨i, hi⟩ := ringHom_of_residue_lifts U W R ht b hR
  have hb (x : L) (g : Gal(A/K)) : g (i (algebraMap L D x)) = i (algebraMap L D x) := by
    obtain ⟨y, hy⟩ := ha _ ⟨x, rfl⟩
    rw [hi]
    unfold b
    rw [← hy]
    exact g.commutes y
  refine ⟨i, stabilizers_of_divisor_integrality k l φ i (sepLevelMap D)
    (fun _ ↦ rfl) hb ?_⟩
  intro u x hx
  have hw : W u ≠ ⊤ := proper_at_level L B _ (divisorialEquiv k l φ u).property.1 D
  have hu : u.val.comap i = W u := comap_eq_of_integral u.property.coatom i hw
    (fun y hy ↦ (hR y u (hi y ▸ hy)).choose)
  rw [← ValuationSubring.mem_comap, hu]
  exact hx

end Nyll.NeukirchUchida.Positive
