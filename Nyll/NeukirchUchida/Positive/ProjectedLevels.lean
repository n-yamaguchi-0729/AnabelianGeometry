/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ProjectionLevel
public import Nyll.NeukirchUchida.Positive.GeometricLevelBound
public import Nyll.NeukirchUchida.Positive.Rank.ProjectedLift

/-! # Common realization of all projected degree tests -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField Module
open Horizontal (GenericFamily)

universe w

variable {K L B : Type*} {A : Type w} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- At each finite model require a projected product only for
elements whose residue germs have nonrepeating Frobenius powers.
All choices of product witnesses are local to that test. -/
def ProjectedLevels (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) A]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (l : Ultrafilter (ℕ × algebraicClosure (ZMod p) A))
    (U : (ℕ × algebraicClosure (ZMod p) A) → ValuationSubring A)
    (W : (ℕ × algebraicClosure (ZMod p) A) → ValuationSubring B)
    (f : ∀ i, ResidueField (W i) →+* ResidueField (U i)) : Prop :=
  ∀ (H : OpenSubgroup Gal(A/perfectClosure K A))
    (M : Type w) [Field M] [Algebra K M] [FiniteDimensional K M]
    [Algebra M A] [IsScalarTower K M A]
    [Algebra M (fixedField H.toSubgroup)] [IsScalarTower M (fixedField H.toSubgroup) A]
    [IsPurelyInseparable M (fixedField H.toSubgroup)] [Algebra (ZMod p) M]
    (k : IntermediateField (ZMod p) M) [Finite k] (s : Set M) [Finite s],
    IsTranscendenceBasis k (Subtype.val : s → M) →
    ∀ b : imageFixedField (onPerfections φ) H,
      (∀ᶠ i in l, AperiodicResidue p (W i) (b : B)) →
        ProjectedResidue p l U W f b (finrank (adjoin k s) M)
          (fun g ↦ ∀ z ∈ s, g (algebraMap M A z) = algebraMap M A z)

variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra.EssFiniteType (ZMod p) K]

/-- A single closure isomorphism suffices for every finite geometric
test. First obtain a lift at one level for each nonconstant function.
The isomorphism constructed from these lifts then agrees with every
other lift, so all of the sharper bounds hold simultaneously. -/
theorem equiv_of_projected_levels (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {l : Ultrafilter I}
    {U : I → ValuationSubring A} {W : I → ValuationSubring B}
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    (hw : GenericFamily l.toFilter W)
    {x : Fin (d + 1) → K} {t : K}
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hL : Algebra.trdeg (ZMod p) L = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    (f : ∀ i, ResidueField (W i) →+* ResidueField (U i))
    (hr : ∃ b : B, ∀ᶠ i in l, AperiodicResidue p (W i) b)
    (hp : ProjectedLevels p φ l U W f) :
    ∃ e : B ≃+* A, (∀ b : B, ∀ᶠ i in l, ∃ hb : b ∈ W i, ∃ ha : e b ∈ U i,
      residue (U i) ⟨e b, ha⟩ = f i (residue (W i) ⟨b, hb⟩)) ∧
      ∀ H : OpenSubgroup Gal(A/perfectClosure K A), GeometricLevelBound p φ e H := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have lift (b : B) (hb : ∀ᶠ i in l, AperiodicResidue p (W i) b) :
      ∃ a : A, ∀ᶠ i in l, ∃ hb : b ∈ W i, ∃ ha : a ∈ U i,
        residue (U i) ⟨a, ha⟩ = f i (residue (W i) ⟨b, hb⟩) := by
    obtain ⟨H, M, _, _, _, _, _, _, _, _, _, k, _, s, _, hs, _, hD⟩ :=
      exists_projection_level p φ (Set.finite_singleton b)
    have hv := hp H M k s hs ⟨b, hD (Set.mem_singleton b)⟩ hb
    obtain ⟨a, ha, _⟩ := ProjectedResidue.lift hl hg hK hx h f hv hb
    exact ⟨a, ha⟩
  obtain ⟨e, he⟩ := equiv_of_eventual_residues hK hL (hg.mono hl) hw f hr lift
  refine ⟨e, he, ?_⟩
  intro H M _ _ _ _ _ _ _ _ _ k _ s hs b
  have : IsScalarTower (ZMod p) K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.EssFiniteType (ZMod p) M := Algebra.EssFiniteType.comp (ZMod p) K M
  have : Algebra.EssFiniteType k M := Algebra.EssFiniteType.of_comp (ZMod p) k M
  have : Finite s := finite_of_isTranscendenceBasis hs
  have := finite_over_basis hs
  exact bound_of_projected_residue hl hg hK hx h f (he b)
    (show 0 < finrank (adjoin k s) M from finrank_pos) (hp H M k s hs b)

end Nyll.NeukirchUchida.Positive
