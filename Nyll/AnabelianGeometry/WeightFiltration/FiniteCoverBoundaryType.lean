/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.OriginalOpenBoundaryGeometry
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Recovering the full boundary count on finite covers -/

public section

open AlgebraicGeometry CategoryTheory AnabelianGeometry.FiniteField

namespace AnabelianGeometry.WeightFiltration

/-- A finite surjective map preserves and reflects properness over the base
when the target is separated and locally of finite type over it. -/
theorem finiteSurjective_proper_iff {V X S : Scheme} (a : V ⟶ X) (q : X ⟶ S)
    [IsFinite a] [Surjective a] [IsSeparated q] [LocallyOfFiniteType q] :
    IsProper (a ≫ q) ↔ IsProper q := by
  constructor
  · intro h
    have : UniversallyClosed q := UniversallyClosed.of_comp_surjective a q
    exact ⟨⟩
  · intro h
    infer_instance

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  {C X : Scheme} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
  [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : X ⟶ C) [IsOpenImmersion j]

/-- A smooth integral open curve is proper exactly when its geometric
boundary is empty. -/
theorem geometricBoundary_card_eq_zero_iff_proper :
    Nat.card (GeometricBoundaryPoint k κ c j) = 0 ↔ IsProper (j ≫ c) := by
  have : Finite (GeometricBoundaryPoint k κ c j) := finite_geometricBoundaryPoint k κ c j
  constructor
  · intro hz
    have hnot : ¬ Nonempty (GeometricBoundaryPoint k κ c j) := fun h =>
      (Nat.ne_of_gt (Nat.card_pos_iff.mpr ⟨h, inferInstance⟩)) hz
    have hsurj : Function.Surjective j := by
      intro x
      by_contra hx
      exact hnot ((geometricBoundaryPoint_nonempty_iff_range_compl k κ c j).mpr ⟨x, hx⟩)
    have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).mpr
      ⟨inferInstance, ⟨hsurj⟩⟩
    infer_instance
  · intro h
    have : IsProper j := IsProper.of_comp j c
    have hd : DenseRange j :=
      j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
    have hc : closure (Set.range j) = Set.range j := j.isClosedMap.isClosed_range.closure_eq
    have hr : Set.range j = Set.univ := hc.symm.trans hd.closure_range
    have hempty : ¬ Nonempty (GeometricBoundaryPoint k κ c j) := fun hb => by
      obtain ⟨x, hx⟩ := (geometricBoundaryPoint_nonempty_iff_range_compl k κ c j).mp hb
      have : x ∉ Set.range j := hx
      rw [hr] at this
      exact this (Set.mem_univ x)
    have : IsEmpty (GeometricBoundaryPoint k κ c j) := not_nonempty_iff.mp hempty
    exact Nat.card_of_isEmpty

variable {D V : Scheme} [IsIntegral D] [IsIntegral V]
  (d : D ⟶ Spec (.of k)) [GeometricallyIntegral d]
  [SmoothOfRelativeDimension 1 d] [IsProper d]
  (i : V ⟶ D) [IsOpenImmersion i]

/-- Once properness agrees, equality of the truncated boundary ranks gives
equality of the actual numbers of geometric cusps. -/
theorem geometricBoundary_card_eq_of_truncated_of_proper_iff
    (hproper : IsProper (j ≫ c) ↔ IsProper (i ≫ d))
    (htrunc : Nat.card (GeometricBoundaryPoint k κ c j) - 1 =
      Nat.card (GeometricBoundaryPoint k κ d i) - 1) :
    Nat.card (GeometricBoundaryPoint k κ c j) = Nat.card (GeometricBoundaryPoint k κ d i) := by
  have hz := (geometricBoundary_card_eq_zero_iff_proper k κ c j).trans
    (hproper.trans (geometricBoundary_card_eq_zero_iff_proper k κ d i).symm)
  by_cases hx : Nat.card (GeometricBoundaryPoint k κ c j) = 0
  · exact hx.trans (hz.mp hx).symm
  · have hy := fun h => hx (hz.mpr h)
    omega

end AnabelianGeometry.WeightFiltration
