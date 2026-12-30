/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # A finite family of curve fields detecting transcendence -/

public section

universe u

open IntermediateField

namespace AlgebraicCurve

variable {k : Type u} {F : Type*} [Field k] [Field F] [Algebra k F]

private theorem transcendental_remove {s : Set F}
    (hs : IsTranscendenceBasis k ((↑) : s → F)) {a : F} (ha : a ∈ s) :
    Transcendental (adjoin k (s \ {a})) a := by
  let i : s := ⟨a, ha⟩
  have he : (Subtype.val : s → F) '' {i}ᶜ = s \ {a} := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.property, fun e ↦ hj (show j = i from Subtype.ext e)⟩
    rintro ⟨hx, hn⟩
    exact ⟨⟨x, hx⟩, fun e ↦ hn (congrArg Subtype.val (show (⟨x, hx⟩ : s) = i from e)), rfl⟩
  rw [← he]
  exact transcendental_adjoin_iff.mpr
    (hs.1.transcendental_adjoin (i := i) (s := {i}ᶜ) (fun h ↦ h rfl))

private theorem exists_transcendental_remove {s : Set F}
    (hs : IsTranscendenceBasis k ((↑) : s → F)) {x : F} (hx : Transcendental k x) :
    ∃ a ∈ s, Transcendental (adjoin k (s \ {a})) x := by
  by_cases he : x ∈ s
  · exact ⟨x, he, transcendental_remove hs he⟩
  have h : AlgebraicIndepOn k id ({x} : Set F) :=
    (algebraicIndependent_singleton_iff (ι := ↥({x} : Set F)) ⟨x, rfl⟩).mpr hx
  have : Algebra.IsAlgebraic (Algebra.adjoin k (insert x s)) F :=
    isAlgebraic_iff_exists_isTranscendenceBasis_subset.mpr ⟨s, Set.subset_insert _ _, hs⟩
  obtain ⟨T, hxt, ht, ht'⟩ := exists_isTranscendenceBasis_between {x} (insert x s)
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h
  have hm : x ∈ T := hxt rfl
  have hd : T \ s = {x} := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      exact Or.resolve_right (ht hy) hn
    rintro rfl
    exact ⟨hm, he⟩
  obtain ⟨a, ⟨ha, hn⟩, hs'⟩ := (AlgebraicIndependent.matroid_isBase_iff.mpr ht')
    |>.eq_exchange_of_sdiff_eq_singleton (AlgebraicIndependent.matroid_isBase_iff.mpr hs) hd
  have ht'' : s \ {a} = T \ {x} := by
    rw [hs']
    ext y
    constructor
    · rintro ⟨⟨hy, hne⟩, hne'⟩
      exact ⟨Or.resolve_left hy hne', hne⟩
    rintro ⟨hy, hne⟩
    exact ⟨⟨Or.inr hy, hne⟩, fun h ↦ hn ((show y = a from h) ▸ hy)⟩
  exact ⟨a, ha, ht''.symm ▸ transcendental_remove ht' hm⟩

variable [Algebra.EssFiniteType k F]

private theorem curve_remove {s : Set F}
    (hs : IsTranscendenceBasis k ((↑) : s → F)) (hsep : Algebra.IsSeparable (adjoin k s) F)
    {a : F} (ha : a ∈ s) : IsCurveOver (adjoin k (s \ {a})) F := by
  let E := adjoin k (s \ {a})
  have ht : (s \ {a}) ∪ {a} = s := by
    ext x
    constructor
    · rintro (⟨hx, _⟩ | rfl)
      · exact hx
      · exact ha
    intro hx
    by_cases he : x = a
    · exact Or.inr he
    exact Or.inl ⟨hx, he⟩
  have he : (adjoin E {a}).restrictScalars k = adjoin k s := by
    unfold E
    rw [adjoin_adjoin_left, ht]
  have hfin : FiniteDimensional E⟮a⟯ F := by
    change Module.Finite ((adjoin E {a}).restrictScalars k) F
    rw [he]
    have halg := hs.isAlgebraic_field
    rw [Subtype.range_coe] at halg
    have := Algebra.EssFiniteType.of_comp k (adjoin k s) F
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hse : Algebra.IsSeparable E⟮a⟯ F := by
    change Algebra.IsSeparable ((adjoin E {a}).restrictScalars k) F
    rwa [he]
  exact isCurveOver_of_transcendental (transcendental_remove hs ha) hfin hse

/-- Finitely many choices of coefficient field present the extension
as a curve and detect every nonconstant function. They come from
omitting one member of a fixed separating transcendence basis. -/
theorem exists_finite_curve_projections (k F : Type*) [Field k] [Field F] [Algebra k F]
    [PerfectField k] [Algebra.EssFiniteType k F] :
    ∃ S : Set (IntermediateField k F), S.Finite ∧ (∀ E ∈ S, IsCurveOver E F) ∧
      ∀ x : F, Transcendental k x → ∃ E ∈ S, Transcendental E x := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  let f (a : F) := adjoin k ((s : Set F) \ {a})
  refine ⟨_, s.finite_toSet.image f, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact curve_remove hs hsep ha
  intro x hx
  obtain ⟨a, ha, ht⟩ := exists_transcendental_remove hs hx
  exact ⟨f a, ⟨a, ha, rfl⟩, ht⟩

end AlgebraicCurve
