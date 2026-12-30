/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPlaceCharacters

/-! # Cofinite quantification on a chart and on the whole curve -/

public section

namespace AlgebraicCurve.Constructible

open Filter

variable {K F I : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  {S : Finset F}

theorem eventually_on_chart_iff (S : Finset F) {p : Place K F → Prop} :
    (∀ᶠ P : chart K S in cofinite, p P.val) ↔ ∀ᶠ P in cofinite, p P := by
  constructor
  · intro h
    have hf := (eventually_cofinite.mp h).image Subtype.val
    filter_upwards [eventually_chart K S, hf.compl_mem_cofinite] with P hp hm
    by_contra hn
    exact hm ⟨⟨P, hp⟩, hn, rfl⟩
  · have hi : Function.Injective (Subtype.val : chart K S → Place K F) := Subtype.val_injective
    exact fun h => hi.tendsto_cofinite.eventually h

theorem infinite_chart [IsAlgClosed K] (P : Place K F) (S : Finset F) :
    Infinite (chart K S) := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places P
  have h : (chart K S).Infinite :=
    frequently_cofinite_mem_iff_infinite.mp (eventually_chart K S).frequently
  exact Set.infinite_coe_iff.mpr h

variable {A : Type*} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}

/-- A quantified point can be either on the chart or among its finitely many
omitted places. -/
theorem Family.exists_place {p : I → Place K F → Prop}
    (h : Family x (fun i => ∃ P : chart K S, p i P.val))
    (he : ∀ P ∉ chart K S, Family x (fun i => p i P)) :
    Family x (fun i => ∃ P, p i P) := by
  classical
  have hf := eventually_cofinite.mp (eventually_chart K S)
  have h' := Family.some_finset hf.toFinset (r := fun P i => p i P)
    (fun P hp => he P (hf.mem_toFinset.mp hp))
  refine (h.union h').congr ?_
  intro i
  constructor
  · rintro (⟨P, hp⟩ | ⟨P, _, hp⟩)
    · exact ⟨P.val, hp⟩
    · exact ⟨P, hp⟩
  · rintro ⟨P, hp⟩
    by_cases hm : P ∈ chart K S
    · exact Or.inl ⟨⟨P, hm⟩, hp⟩
    · exact Or.inr ⟨P, hf.mem_toFinset.mpr hm, hp⟩

end AlgebraicCurve.Constructible
