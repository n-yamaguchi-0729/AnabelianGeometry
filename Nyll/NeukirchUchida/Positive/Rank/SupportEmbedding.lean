/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.SupportFibres
public import Nyll.NeukirchUchida.Positive.ClosedGenerators
public import Nyll.NeukirchUchida.Positive.IntegralAnchor

/-! # Gluing a family of lifts with prescribed pole sets -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K A B : Type*} [Field K] [Field A] [Field B] [IsAlgClosed A] [IsAlgClosed B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra K A] [Algebra.IsAlgebraic K A]
    [Algebra k A] [IsScalarTower k K A] [Algebra l B]
    (p : ℕ) [Fact p.Prime] [CharP B p]

local notation "D" => {V : ValuationSubring A // IsDivisorial k (V.comap (algebraMap K A))}

/-- Constant specializations on both sides force lifts with
prescribed support and a single normalized residue value to agree
with one field embedding, on all functions with nonconstant
reduction. The resulting map preserves integrality everywhere. -/
theorem embedding_of_support (W : D → ValuationSubring B) (v : D)
    (hv : ∃ x, AperiodicResidue p (W v) x) (hw : ∀ u, IsCoatom (W u))
    (hA : ∀ s : Set A, s.Finite → ∃ u : D, ∀ a ∈ s,
      ∃ b : algebraicClosure k A, a - (b : A) ∈ u.val.nonunits)
    (hB : ∀ s : Set B, s.Finite → ∃ u : D, ∀ a ∈ s,
      ∃ b : algebraicClosure l B, a - (b : B) ∈ (W u).nonunits)
    (f : ResidueField (W v) ≃+* ResidueField v.val)
    (h : ∀ b, AperiodicResidue p (W v) b → ∃ a : A,
      (∀ u : D, b ∈ W u ↔ a ∈ u.val) ∧ MatchesReduction p f b a 0 0) :
    ∃ i : B →+* A, (∀ u : D, W u ≤ u.val.comap i) ∧
      ∀ b, AperiodicResidue p (W v) b → MatchesReduction p f b (i b) 0 0 := by
  let S := {b | AperiodicResidue p (W v) b}
  let x : S → B := Subtype.val
  choose y hy hf using fun b : S ↦ h b b.property
  have hgen : Subfield.closure (Set.range x) = ⊤ := by
    rw [show Set.range x = S from Subtype.range_coe]
    exact closure_aperiodic hv
  obtain ⟨e, he⟩ := residue_constants k l v.val (W v) f
  let i := (algebraMap (algebraicClosure k A) A).comp e.toRingHom
  let j := algebraMap (algebraicClosure l B) B
  have ha (s : Set A) (hs : s.Finite) :
      ∃ u : D, ∀ a ∈ s, ∃ c, a - i c ∈ u.val.nonunits := by
    obtain ⟨u, hu⟩ := hA s hs
    refine ⟨u, fun a h' ↦ ?_⟩
    obtain ⟨b, hb⟩ := hu a h'
    obtain ⟨c, rfl⟩ := e.surjective b
    exact ⟨c, hb⟩
  have hx (u : D) (b : S) (c) : x b - j c ∈ (W u).nonunits ↔ y b - i c ∈ u.val.nonunits :=
    constant_fibres_of_support k l p W v f h e he b.property (hy b) (hf b) u c
  obtain ⟨g, hg⟩ := embedding_of_constant_fibres (fun u : D ↦ u.val) W i j
    (fun u c ↦ integral_constant k u.val (e c)) (fun u ↦ integral_constant l (W u))
    ha hB x y hgen hx
  refine ⟨g, fun u ↦ integral_of_aperiodic_support hv (hw v) u.val (W u) (hw u).1 g ?_,
    fun b hb ↦ ?_⟩
  · intro b hb
    rw [show g b = y ⟨b, hb⟩ from hg ⟨b, hb⟩]
    exact hy ⟨b, hb⟩ u
  rw [show g b = y ⟨b, hb⟩ from hg ⟨b, hb⟩]
  exact hf ⟨b, hb⟩

end Nyll.NeukirchUchida.Positive
