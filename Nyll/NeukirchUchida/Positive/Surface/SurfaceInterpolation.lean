/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Surface.SurfaceResidues
public import Nyll.NeukirchUchida.Positive.Rank.CofinalProfiles

/-! # The surface problem in terms of lifting residue values -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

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

/-- The canonical isomorphism at a lifted divisor of a surface,
normalized by the actual residue fields of the two ground fields. -/
noncomputable def surfaceResidueMap (hd : Algebra.trdeg k K = 2) (u : Divs k K A) :
    ResidueField (w u) ≃+* ResidueField u.val :=
  (surface_residue_realization k l φ hd u).choose

theorem surfaceResidueMap_realizes (hd : Algebra.trdeg k K = 2) (u : Divs k K A) :
    RealizesResidue φ u.val (w u) (surfaceResidueMap k l φ hd u) :=
  (surface_residue_realization k l φ hd u).choose_spec.1

/-- In dimension two the residue isomorphisms are constructed
unconditionally. Realization now reduces to interpolation of single
functions at finite separable levels, with no coherence or Galois
conditions on the chosen functions. -/
theorem surface_realization_iff_interpolation (hd : Algebra.trdeg k K = 2) :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ C : J, ∃ D ≥ C, ∃ E : I,
        LiftsResiduesAtLevel k l φ (ringChar K) (surfaceResidueMap k l φ hd) E D := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have h₂ : Algebra.trdeg k K = ↑(0 + 2 : ℕ) := by rw [hd]; norm_num
  rw [ringChar.eq K p]
  exact realization_iff_cofinal_profiles k l φ p (surfaceResidueMap k l φ hd)
    h₂ (surfaceResidueMap_realizes k l φ hd)

end Nyll.NeukirchUchida.Positive
