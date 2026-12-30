/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Charts.ProperOpenAffine
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover

/-! # Two affine opens with prescribed disjoint finite complements -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)

/-- Remove exactly the indicated finite set of closed points. -/
def chartAvoid (S : Set (Place K F)) (hs : S.Finite) : M.C.Opens := by
  let z (P : Place K F) := (M.placeEquiv.symm P).val
  have closed : IsClosed (z '' S) := by
    rw [← Set.biUnion_of_singleton (z '' S)]
    apply (hs.image z).isClosed_biUnion
    rintro _ ⟨P, _, rfl⟩
    exact (M.placeEquiv.symm P).property
  exact ⟨(z '' S)ᶜ, closed.isOpen_compl⟩

theorem mem_chartAvoid {S : Set (Place K F)} (hs : S.Finite) (P : Place K F) :
    (M.placeEquiv.symm P).val ∈ M.chartAvoid S hs ↔ P ∉ S := by
  constructor
  · intro h hp
    exact h ⟨P, hp, rfl⟩
  · rintro h ⟨R, hr, e⟩
    have eq : R = P := M.placeEquiv.symm.injective (Subtype.ext e)
    exact h (eq ▸ hr)

private theorem chartAvoid_generic {S : Set (Place K F)} (hs : S.Finite) :
    genericPoint M.C ∈ M.chartAvoid S hs := by
  rintro ⟨P, _, e⟩
  exact M.closed_ne_generic (M.placeEquiv.symm P) e

private theorem chartAvoid_proper {S : Set (Place K F)} (hs : S.Finite) (h : S.Nonempty) :
    M.chartAvoid S hs ≠ ⊤ := by
  obtain ⟨P, hp⟩ := h
  intro e
  have he := M.mem_chartAvoid hs P
  rw [e] at he
  exact (he.mp (Set.mem_univ _)) hp

variable [IsAlgClosed K]

/-- The two proper affine charts and their overlap all contain the generic point. -/
theorem exists_cover_avoiding {S T : Set (Place K F)} (hs : S.Finite) (ht : T.Finite)
    (hs' : S.Nonempty) (ht' : T.Nonempty) (hd : Disjoint S T) :
    ∃ V : M.C.TwoAffineOpenCover, Nonempty V.U0 ∧ Nonempty V.U1 ∧
      Nonempty ↥(V.U0 ⊓ V.U1) ∧
      (∀ P, (M.placeEquiv.symm P).val ∈ V.U0 ↔ P ∉ S) ∧
      (∀ P, (M.placeEquiv.symm P).val ∈ V.U1 ↔ P ∉ T) := by
  let U := M.chartAvoid S hs
  let W := M.chartAvoid T ht
  have u : Nonempty U := ⟨⟨_, M.chartAvoid_generic hs⟩⟩
  have w : Nonempty W := ⟨⟨_, M.chartAvoid_generic ht⟩⟩
  let Z : M.C.Opens := U ⊓ W
  have v : Nonempty Z := ⟨⟨_, M.chartAvoid_generic hs, M.chartAvoid_generic ht⟩⟩
  have hU : U ≠ ⊤ := M.chartAvoid_proper hs hs'
  have hW : W ≠ ⊤ := M.chartAvoid_proper ht ht'
  have hV : U ⊓ W ≠ ⊤ := fun e => hU (top_unique (e.ge.trans inf_le_left))
  have all : U ⊔ W = ⊤ := by
    apply top_unique
    intro x _
    change x ∈ U ∨ x ∈ W
    by_cases hx : x ∈ U
    · exact .inl hx
    right
    change ¬x ∉ (fun P => (M.placeEquiv.symm P).val) '' S at hx
    obtain ⟨P, hp, rfl⟩ := not_not.mp hx
    exact (M.mem_chartAvoid ht P).mpr (Set.disjoint_left.mp hd hp)
  let V : M.C.TwoAffineOpenCover :=
    ⟨U, W, isAffineOpen_of_ne_top_of_isAlgClosed M.toBase U hU,
      isAffineOpen_of_ne_top_of_isAlgClosed M.toBase W hW, all,
      isAffineOpen_of_ne_top_of_isAlgClosed M.toBase Z hV⟩
  exact ⟨V, u, w, v, M.mem_chartAvoid hs, M.mem_chartAvoid ht⟩

end AlgebraicCurve.CurveModel
