/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MatchedIntegral
public import Nyll.NeukirchUchida.Positive.Rank.LevelInterpolation
public import Nyll.NeukirchUchida.Positive.Rank.IntegralDivisors

/-! # Recognition by interpolating single functions at finite levels -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing GaloisLevel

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

/-- Every separable finite-level restriction of a lifted proper
valuation of the base remains proper. -/
theorem proper_at_level (F : Type*) [Field F] (H : Type*) [Field H] [Algebra F H]
    (U : ValuationSubring H) (h : U.comap (algebraMap F H) ≠ ⊤)
    (X : FiniteGaloisIntermediateField F (separableClosure F H)) :
    U.comap (sepLevelMap X) ≠ ⊤ := by
  intro he
  apply h
  apply top_unique
  intro x _
  have hx : algebraMap F X x ∈ U.comap (sepLevelMap X) := by
    rw [he]
    exact ValuationSubring.mem_top _
  exact hx

/-- On a finite pair of levels, the residue maps may be chosen
locally. Each function must lift individually to the other level.
A function from the base must lift to a function from the base.
There are no relations between the choices for distinct functions. -/
def InterpolatesLevel (E : I) (D : J) : Prop :=
  let U := fun u : Divs k K A ↦ u.val.comap (sepLevelMap E)
  let W := fun u : Divs k K A ↦ (divisorialEquiv k l φ u).val.comap (sepLevelMap D)
  ∃ r : ∀ u, W u →+* ResidueField (U u),
    ∀ b : D, ∃ a : E, (b ∈ (algebraMap L D).range → a ∈ (algebraMap K E).range) ∧
      ∀ u, ∀ ha : a ∈ U u, ∃ hb : b ∈ W u,
        r u ⟨b, hb⟩ = residue (U u) ⟨a, ha⟩

/-- Interpolating the profiles one at a time is equivalent to a
single embedding over an embedding of the base fields which preserves
the entire list of integral loci. -/
theorem interpolatesLevel_iff (E : I) (D : J) :
    InterpolatesLevel k l φ E D ↔
      ∃ j : D →+* E, (∀ a : L, j (algebraMap L D a) ∈ (algebraMap K E).range) ∧
        ∀ (u : Divs k K A) (x : D), sepLevelMap D x ∈ (divisorialEquiv k l φ u).val ↔
          sepLevelMap E (j x) ∈ u.val := by
  let U := fun u : Divs k K A ↦ u.val.comap (sepLevelMap E)
  let W := fun u : Divs k K A ↦ (divisorialEquiv k l φ u).val.comap (sepLevelMap D)
  have hu (u) : IsCoatom (U u) :=
    coatom_comap u.property.coatom _ (proper_at_level K A u.val u.property.1 E)
  have hw (u) : W u ≠ ⊤ := proper_at_level L B _ (divisorialEquiv k l φ u).property.1 D
  have ha (s : Set E) (hs : s.Finite) : ∃ u, s ⊆ U u := by
    obtain ⟨V, hv, he⟩ := integral_divisor_above (K := K) k _ (hs.image (sepLevelMap E))
    exact ⟨⟨V, hv⟩, fun x hx ↦ he ⟨x, hx, rfl⟩⟩
  have he := embedding_iff_residue_lifts U W hu hw ha
    (fun b a ↦ b ∈ (algebraMap L D).range → a ∈ (algebraMap K E).range)
  rw [show InterpolatesLevel k l φ E D ↔ _ from he.symm]
  constructor
  · rintro ⟨j, hj, hv⟩
    exact ⟨j, fun a ↦ hj _ ⟨a, rfl⟩, hv⟩
  rintro ⟨j, hj, hv⟩
  refine ⟨j, ?_, hv⟩
  rintro _ ⟨a, rfl⟩
  exact hj a

/-- Interpolation on cofinal matched finite levels characterizes
realization of the entire isomorphism. Neither field embeddings nor
their compatibility need to be part of the finite-level data. -/
theorem realization_iff_matched_interpolation :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ C : J, ∃ D ≥ C, ∃ E : I,
        Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ) E D ∧
        InterpolatesLevel k l φ E D := by
  simp only [interpolatesLevel_iff]
  exact realization_iff_matched_integral k l φ

end Nyll.NeukirchUchida.Positive
