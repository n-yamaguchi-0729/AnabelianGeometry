/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.GenusZero.Naturality
public import Nyll.SchemeTheory.ProjectiveSpace.PuncturedProjectiveLineBaseChange
import Mathlib.Tactic.FinCases

/-!
# Rational punctures on the projective line

We use the same open subscheme of Proj as the geometric fundamental group
calculation. On rational point labels its complement for the standard triple
is exactly the domain of the fourth cross-ratio parameter.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open AnabelianGeometry.ProjectiveLine AlgebraicGeometry AlgebraicGeometry.ProjSpace

universe u v

variable {K : Type u} [Field K] {ι : Type v} [Fintype ι]

/-- The punctures associated to an ordered configuration, forgetting their order. -/
def boundary (x : Marking K ι) : Finset (Projectivization K (K × K)) := Finset.univ.map x

theorem card_boundary (x : Marking K ι) : (boundary x).card = 3 + Fintype.card ι := by
  rw [boundary, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]

theorem mem_boundary (x : Marking K ι) (p : Projectivization K (K × K)) :
    p ∈ boundary x ↔ ∃ i, x i = p := by
  simp only [boundary, Finset.mem_map, Finset.mem_univ, true_and]

theorem mem_complement_iff (x : Marking K ι) (z : projectiveLineScheme K) :
    z ∈ rationalConfigurationOpen (boundary x) ↔ ∀ i, z ≠ projectiveRationalPoint (x i) := by
  rw [mem_rationalConfigurationOpen_iff]
  constructor
  · exact fun h i => h _ ((mem_boundary x _).mpr ⟨i, rfl⟩)
  · intro h p hp
    obtain ⟨i, rfl⟩ := (mem_boundary x p).mp hp
    exact h i

/-- The zero, infinity, one marking, with no additional labels. -/
def triple (K : Type u) [Field K] : Marking K (Fin 0) := standard default

/-- The projective line over the given field minus zero, infinity and one. -/
abbrev threePunctured (K : Type u) [Field K] : (projectiveLineScheme K).Opens :=
  rationalConfigurationOpen (boundary (triple K))

theorem mem_threePunctured_iff (p : Projectivization K (K × K)) :
    projectiveRationalPoint p ∈ threePunctured K ↔ ∀ i : Fin 3, p ≠ frame K i := by
  refine (mem_complement_iff (triple K) (projectiveRationalPoint p)).trans ?_
  constructor
  · exact fun h i e => h (.inl i) (congrArg projectiveRationalPoint e)
  · intro h j
    cases j with
    | inl i => exact projectiveRationalPoint_injective.ne (h i)
    | inr i => exact Fin.elim0 i

theorem affine_mem_threePunctured_iff (a : K) :
    projectiveRationalPoint (affinePoint a) ∈ threePunctured K ↔ a ≠ 0 ∧ a ≠ 1 := by
  rw [mem_threePunctured_iff]
  constructor
  · exact fun h => ⟨fun e => h 0 (congrArg affinePoint e), fun e => h 2 (congrArg affinePoint e)⟩
  · rintro ⟨h₀, h₁⟩ i
    fin_cases i
    · exact affinePoint_injective.ne h₀
    · exact affinePoint_ne_infinityPoint _
    · exact affinePoint_injective.ne h₁

/-- Admissible affine parameters give exactly the projective point labels
whose associated scheme points belong to the three-punctured open. -/
def affineChart (K : Type u) [Field K] :
    {t : K // t ≠ 0 ∧ t ≠ 1} ≃
      {p : Projectivization K (K × K) // projectiveRationalPoint p ∈ threePunctured K} :=
  Equiv.ofBijective
    (fun t => ⟨affinePoint t.val, (affine_mem_threePunctured_iff _).mpr t.property⟩) (by
      constructor
      · intro s t h
        exact Subtype.ext (affinePoint_injective (congrArg Subtype.val h))
      · rintro ⟨p, hp⟩
        rcases eq_infinityPoint_or_exists_affinePoint p with e | ⟨t, rfl⟩
        · exact ((mem_threePunctured_iff p).mp hp 1 e).elim
        · exact ⟨⟨t, (affine_mem_threePunctured_iff _).mp hp⟩, rfl⟩)

/-- The four-point orbit, expressed as a rational projective point in the
same open that occurs in the fundamental group calculation. -/
def fourthPoint (K : Type u) [Field K] :
    Quotient (projectiveSetoid K (Fin 1)) ≃
      {p : Projectivization K (K × K) // projectiveRationalPoint p ∈ threePunctured K} :=
  (fourPoints K).trans (affineChart K)

theorem fourthPoint_mk (x : Marking K (Fin 1)) :
    (fourthPoint K (Quotient.mk _ x)).val =
      affinePoint (crossRatio (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inr 0))) := rfl

end Nyll.ModuliOfCurves.GenusZero
