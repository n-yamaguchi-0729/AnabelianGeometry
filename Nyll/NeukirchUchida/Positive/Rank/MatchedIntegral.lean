/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorStabilizers
public import Nyll.NeukirchUchida.Positive.Rank.DivisorRecognition
public import Nyll.NeukirchUchida.Positive.Rank.SeparableEmbeddings
public import Nyll.NeukirchUchida.Positive.Rank.MatchedEmbeddings

/-! # A geometric embedding test for finite Galois levels -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel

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

/-- Separating base fields and divisors of finite Galois extensions
suffices for realization. On each matched pair the input is a single
embedding into its partner over some embedding of base fields. It
is tested by the loci on which its functions are integral. -/
theorem realization_iff_matched_integral :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ C : J, ∃ D ≥ C, ∃ E : I,
        Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ) E D ∧
        ∃ j : D →+* E, (∀ a : L, j (algebraMap L D a) ∈ (algebraMap K E).range) ∧
          ∀ (u : Divs k K A) (x : D), sepLevelMap D x ∈ (divisorialEquiv k l φ u).val ↔
            sepLevelMap E (j x) ∈ u.val := by
  constructor
  · rintro ⟨e, he⟩ D
    obtain ⟨E, hm⟩ := exists_match (onSeparables φ).symm D
    let m := hm.symm
    let i := e.toRingHom.comp (sepLevelMap D)
    have hs (x : D) (g : Gal(A/K)) (hg : φ g (sepLevelMap D x) = sepLevelMap D x) :
        g (i x) = i x := (realization_iff_stabilizers k φ e).mp he g _ hg
    obtain ⟨n, j, hb, hj⟩ := matched_power_over_base l φ m i hs
    refine ⟨D, le_rfl, E, m, j, hb, ?_⟩
    intro u x
    rw [hj, (realization_iff_divisors k l φ e).mp he u]
    have : NeZero (ringExpChar E ^ n) :=
      ⟨pow_ne_zero _ (expChar_pos E (ringExpChar E)).ne'⟩
    exact ⟨fun hx ↦ u.val.pow_mem (show i x ∈ u.val from hx) _,
      fun hx ↦ Horizontal.mem_of_pow_mem u.val hx⟩
  intro h
  apply (realization_iff_separable_embeddings k l φ).mpr
  intro C
  obtain ⟨D, hD, E, m, j, hb, hu⟩ := h C
  let i := (sepLevelMap E).comp j
  have hi (a : L) (g : Gal(A/K)) : g (i (algebraMap L D a)) = i (algebraMap L D a) := by
    obtain ⟨b, hb⟩ := hb a
    unfold i
    rw [RingHom.comp_apply, ← hb]
    exact g.commutes b
  exact ⟨D, hD, i, stabilizers_of_divisor_integrality k l φ i (sepLevelMap D)
    (fun _ ↦ rfl) hi (fun u x ↦ (hu u x).mp)⟩

end Nyll.NeukirchUchida.Positive
