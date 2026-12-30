/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompactResidueLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteGaloisSplitGeometricBoundary
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Presenting compact lifts on opens with empty boundary -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- Emptiness of the geometric complement in the second projection
convention implies that the original open immersion is an isomorphism. -/
theorem isIso_of_empty_coefficient_boundary
    {k K : Type} [Field k] [Field K] [Algebra k K]
    {C X : Scheme} (c : C ⟶ Spec (.of k)) (j : X ⟶ C) [IsOpenImmersion j]
    (h : let b := Spec.algebraMap k K
      IsEmpty ↥((Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom))ᶜ)) :
    IsIso j := by
  let b := Spec.algebraMap k K
  have : Surjective b := ⟨fun _ => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  refine (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨inferInstance, ⟨?_⟩⟩
  intro z
  obtain ⟨x, rfl⟩ := (pullback.fst c b).surjective z
  change x ∈ (pullback.fst c b) ⁻¹' Set.range j
  rw [← geometricBoundary_range_projection]
  by_contra hx
  exact h.false ⟨x, hx⟩

/-- An open complementary to a divisor supported on an empty family of
sections is the entire model. -/
theorem isIso_supportComplement_of_empty_sections
    {C B : Scheme} {M : Type} [IsEmpty M] (I : C.IdealSheafData)
    (m : M → (B ⟶ C)) (h : (I.support : Set C) = ⋃ i, Set.range (m i)) :
    IsIso I.supportComplement.ι := by
  refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨?_⟩⟩
  intro x
  change x ∈ Set.range I.supportComplement.ι
  rw [Scheme.Opens.range_ι]
  change x ∉ (I.support : Set C)
  rw [h]
  intro hx
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
  exact isEmptyElim i

/-- A compact lift gives the required open lift when the chosen open
immersions are isomorphisms. -/
theorem CompactResidueLift.open_of_isIso
    {S B C D X Y : Scheme} {s : S ⟶ B} {c : C ⟶ B} {d : D ⟶ B}
    (h : CompactResidueLift s c d) (j : X ⟶ C) (i : Y ⟶ D) [IsIso j] [IsIso i] :
    MarkedResidueOpenIsomorphismsLift s c d j i := by
  unfold MarkedResidueOpenIsomorphismsLift
  intro f g u v W H hcomp hW
  obtain ⟨F, hF, hres⟩ := h W hW
  let I := asIso j ≪≫ F ≪≫ (asIso i).symm
  have hI : I.hom ≫ i = j ≫ F.hom := by
    change (j ≫ F.hom ≫ inv i) ≫ i = _
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hu : u ≫ pullback.snd s c = pullback.snd s f ≫ j :=
    (coefficientBaseChange_isPullback s c j).w
  have hv : v ≫ pullback.snd s d = pullback.snd s g ≫ i :=
    (coefficientBaseChange_isPullback s d i).w
  refine ⟨I, ?_, ?_⟩
  · change I.hom ≫ i ≫ d = j ≫ c
    rw [← Category.assoc, hI, Category.assoc, hF]
  · apply (cancel_mono i).mp
    rw [Category.assoc, ← hv, ← Category.assoc, ← hcomp, Category.assoc,
      hres, ← Category.assoc, hu, Category.assoc, Category.assoc _ I.hom, hI]

end AnabelianGeometry.WeightFiltration
