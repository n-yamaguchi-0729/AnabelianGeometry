/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorEquivalence
public import Nyll.NeukirchUchida.Positive.Rank.ResidueGroups
public import Nyll.NeukirchUchida.Horizontal.LimitGonality
public import Mathlib.Algebra.Field.ZMod

/-! # Divisor matches with a realization on the residue closures -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal
open Horizontal (fiberConstants residueAction)

universe u v w z

/-- Induction on the residue dimension. The conjugation identity
is required on the algebraic closures, so it also detects the
inseparable ambiguity on the base. -/
def RealizationAt (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) (L : Type v) (A : Type w) (B : Type z)
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B],
    Algebra.trdeg (ZMod p) K = d → Algebra.trdeg (ZMod p) L = d →
    ∀ φ : Gal(A/K) ≃ₜ* Gal(B/L),
      ∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]

/-- A pair of matched prolongations and a representative of the
Frobenius orbit of the induced residue correspondence. -/
structure DivisorMatch (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (U : ValuationSubring A)
    (p d : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L] where
  /-- Matched prolongation. -/
  W : ValuationSubring B
  /-- Divisoriality at the source. -/
  left : IsDivisorial (ZMod p) (U.comap (algebraMap K A))
  /-- Divisoriality at the target. -/
  right : IsDivisorial (ZMod p) (W.comap (algebraMap L B))
  /-- Dimension of the ambient field. -/
  degree : Algebra.trdeg (ZMod p) L = ↑(d + 1)
  /-- Correspondence of decomposition groups. -/
  decomp : ∀ g, g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L
  /-- Correspondence of inertia groups. -/
  inertia : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L
  /-- A residue isomorphism on the closures. -/
  e : ResidueField W ≃+* ResidueField U
  /-- Compatibility with the decomposition group action. -/
  action : ∀ (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L),
    t.val = φ s.val → ∀ x, e (residueAction L W t x) = residueAction K U s (e x)

variable {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A}
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]

/-- Restriction of the matched place to the target field. -/
noncomputable abbrev DivisorMatch.place (P : DivisorMatch φ U p d) :=
  P.W.comap (algebraMap L B)

/-- The transported residue is algebraic over the relative constants.
This condition is independent of the Frobenius representative. -/
def DivisorMatch.specializes (P : DivisorMatch φ U p d)
    (F : IntermediateField (ZMod p) L) (t : K) : Prop :=
  letI := ((algebraMap (ResidueField P.place) (ResidueField P.W)).comp
    (algebraMap (fiberConstants F P.place) (ResidueField P.place))).toAlgebra
  ∃ ht : algebraMap K A t ∈ U, IsAlgebraic (fiberConstants F P.place)
    (P.e.symm (residue U ⟨algebraMap K A t, ht⟩))

variable [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]

/-- The induction hypothesis on the residue dimension supplies the
match without requiring the imperfect base residues to be isomorphic. -/
theorem match_divisor (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (ih : RealizationAt.{u, v, w, z} p d)
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 1))
    (hL : Algebra.trdeg (ZMod p) L = ↑(d + 1))
    (hu : IsDivisorial (ZMod p) (U.comap (algebraMap K A))) :
    Nonempty (DivisorMatch φ U p d) := by
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  obtain ⟨W, hw, hD, hI⟩ := divisorial_correspondence (ZMod p) (ZMod p) φ hu
  obtain ⟨ψ, hψ⟩ := residue_groups p hD hI
  have := (residue_perfection_galois K U p).1
  have := (residue_perfection_galois L W p).1
  obtain ⟨_, _, hk⟩ := hu.residue hK
  obtain ⟨_, _, hl⟩ := hw.residue hL
  obtain ⟨e, he⟩ := ih _ _ _ _ hk hl ψ
  refine ⟨⟨W, hu, hw, hL, hD, hI, e, fun s t ht x ↦ ?_⟩⟩
  rw [← hψ s t ht, he, e.apply_symm_apply]

end Nyll.NeukirchUchida.Positive
