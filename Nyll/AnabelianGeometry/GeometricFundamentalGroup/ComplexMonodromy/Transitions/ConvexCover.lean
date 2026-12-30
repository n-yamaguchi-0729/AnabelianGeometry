/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Pi

/-!
# A bounded convex cover of the punctured plane

For each deleted point choose one of four open half-planes missing the
point. Their intersections cover the complement and are indexed by the
independent choices. Empty intersections need not be discarded.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Set

private def halfPlane (a : ℂ) : Bool × Bool → Set ℂ
  | (false, false) => {z | z.re < a.re}
  | (false, true) => {z | a.re < z.re}
  | (true, false) => {z | z.im < a.im}
  | (true, true) => {z | a.im < z.im}

private theorem halfPlane_properties (a : ℂ) (i : Bool × Bool) :
    IsOpen (halfPlane a i) ∧ Convex ℝ (halfPlane a i) ∧ a ∉ halfPlane a i := by
  rcases i with ⟨_ | _, _ | _⟩
  · exact ⟨isOpen_lt Complex.continuous_re continuous_const,
      convex_halfSpace_lt Complex.reLm.isLinear _, lt_irrefl a.re⟩
  · exact ⟨isOpen_lt continuous_const Complex.continuous_re,
      convex_halfSpace_gt Complex.reLm.isLinear _, lt_irrefl a.re⟩
  · exact ⟨isOpen_lt Complex.continuous_im continuous_const,
      convex_halfSpace_lt Complex.imLm.isLinear _, lt_irrefl a.im⟩
  · exact ⟨isOpen_lt continuous_const Complex.continuous_im,
      convex_halfSpace_gt Complex.imLm.isLinear _, lt_irrefl a.im⟩

private theorem exists_mem_halfPlane {z a : ℂ} (hne : z ≠ a) :
    ∃ i, z ∈ halfPlane a i := by
  rcases lt_trichotomy z.re a.re with h | h | h
  · exact ⟨(false, false), h⟩
  · rcases lt_trichotomy z.im a.im with h' | h' | h'
    · exact ⟨(true, false), h'⟩
    · exact (hne (Complex.ext h h')).elim
    · exact ⟨(true, true), h'⟩
  · exact ⟨(false, true), h⟩

/-- The complement of a finite set in the complex plane has an open convex
cover of size at most four to the number of punctures. -/
theorem exists_open_convex_cover {s : Set ℂ} (hs : s.Finite) :
    ∃ U : Fin (4 ^ s.ncard) → Set ℂ,
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ U i ⊆ sᶜ) ∧
        ∀ z ∈ sᶜ, ∃ i, z ∈ U i := by
  classical
  let := hs.fintype
  have hcard : Fintype.card (s → Bool × Bool) = 4 ^ s.ncard := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => ⋂ a : s, halfPlane a.val (e.symm i a), fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact isOpen_iInter_of_finite fun a => (halfPlane_properties _ _).1
  · exact convex_iInter fun a => (halfPlane_properties _ _).2.1
  · intro z hz hzs
    exact (halfPlane_properties z _).2.2 (mem_iInter.mp hz ⟨z, hzs⟩)
  · intro z hz
    have h (a : s) : ∃ i, z ∈ halfPlane a.val i :=
      exists_mem_halfPlane fun h => hz (h.symm ▸ a.property)
    choose i hi using h
    refine ⟨e i, mem_iInter.mpr fun a => ?_⟩
    rw [e.symm_apply_apply]
    exact hi a

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
