/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.ConstructibleGenericOpen
public import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Extending generic section coverage to geometric field points -/

/-! # Field points on the open covered by split sections -/

@[expose] public section

noncomputable section

open CategoryTheory Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Over an open containing the generic point, every field-valued point of a
separated scheme whose generic fiber is covered by finitely many sections
is the actual scalar extension of one of those sections. -/
theorem exists_generic_open_fieldPoint_eq_section
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [IsSeparated f]
    [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace X] [QuasiSeparatedSpace X]
    [IsLocallyNoetherian X] {I : Type*} [Finite I]
    (sections : I → (Y ⟶ X)) (hSections : ∀ i, sections i ≫ f = 𝟙 Y)
    {η : Y} (hη : IsGenericPoint η (Set.univ : Set Y))
    (hCover : ∀ x : X, f x = η → ∃ i, x ∈ Set.range (sections i)) :
    ∃ U : Y.Opens, η ∈ U ∧
      ∀ (κ : Type u) [Field κ] (p : Spec (.of κ) ⟶ X),
        f (p (IsLocalRing.closedPoint κ)) ∈ U → ∃ i, p = (p ≫ f) ≫ sections i := by
  have hClosed (i : I) : IsClosedImmersion (sections i) := by
    have : IsClosedImmersion (sections i ≫ f) := by rw [hSections i]; infer_instance
    exact IsClosedImmersion.of_comp (sections i) f
  let : ∀ i, IsClosedImmersion (sections i) := hClosed
  let : ∀ i, LocallyOfFinitePresentation (sections i) := fun _ => inferInstance
  let : ∀ i, QuasiCompact (sections i) := fun _ => inferInstance
  obtain ⟨U, hηU, hU⟩ := f.exists_generic_open_covered_by_ranges sections hη hCover
  refine ⟨U, hηU, fun κ _ p hp => ?_⟩
  obtain ⟨i, hi⟩ := hU (p (IsLocalRing.closedPoint κ)) hp
  have hRange : Set.range p ⊆ Set.range (sections i) := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (IsLocalRing.closedPoint κ)]
    exact hi
  obtain ⟨q, hq⟩ :=
    IsClosedImmersion.exists_lift_of_isReduced_of_range_subset (sections i) p hRange
  have hBase : q = p ≫ f := by rw [← hq, Category.assoc, hSections i, Category.comp_id]
  exact ⟨i, hq.symm.trans (congrArg (fun v => v ≫ sections i) hBase)⟩

end AlgebraicGeometry.Scheme.Hom
