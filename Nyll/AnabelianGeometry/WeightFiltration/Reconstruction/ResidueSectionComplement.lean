/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceMarkedResidueSections
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # Restricting a residue isomorphism to complements of single sections -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The original punctured model specializes to the complement of the
literal residue section. -/
theorem residueSection_complement_range
    {A S C X : Scheme} (s : S ⟶ A) (c : C ⟶ A) (i : X ⟶ C)
    (m : A ⟶ C) (hm : m ≫ c = 𝟙 _) (hx : (Set.range i)ᶜ = Set.range m) :
    (Set.range (coefficientModelMap s c i))ᶜ =
      Set.range (chosenPlaceResidueSection s c m hm) := by
  rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback
    (coefficientBaseChange_isPullback s c i), ← Set.preimage_compl, hx]
  exact (chosenPlaceResidueSection_projections s c m hm).2.2.symm

/-- The residue fibre of the complement is nonempty. Its compactification
cannot be exhausted by the single point of a section. -/
theorem residueSection_complement_nonempty
    {A C X : Scheme} {k : Type} [Field k] (s : Spec (.of k) ⟶ A)
    (c : C ⟶ A) [SmoothOfRelativeDimension 1 c] (i : X ⟶ C)
    (m : A ⟶ C) (hm : m ≫ c = 𝟙 _) (hx : (Set.range i)ᶜ = Set.range m) :
    Nonempty (pullback s (i ≫ c) : Scheme) := by
  let t := chosenPlaceResidueSection s c m hm
  let Y := pullback s c
  let d := pullback.fst s c
  have : SmoothOfRelativeDimension 1 d :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback s c).flip inferInstance
  by_contra h
  have hsurj : Function.Surjective t := by
    intro y
    change y ∈ Set.range (chosenPlaceResidueSection s c m hm)
    rw [← residueSection_complement_range s c i m hm hx]
    rintro ⟨x, _⟩
    exact h ⟨x⟩
  have : Subsingleton Y := by
    constructor
    intro y z
    obtain ⟨a, rfl⟩ := hsurj y
    obtain ⟨b, rfl⟩ := hsurj z
    exact congrArg t (Subsingleton.elim a b)
  have : IrreducibleSpace Y := { toNonempty := ⟨t (IsLocalRing.closedPoint k)⟩ }
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension d 1
  rw [topologicalKrullDim_eq_zero_of_subsingleton, Nat.cast_one] at dim
  exact zero_ne_one dim

/-- A compact residue isomorphism taking the auxiliary point to the other
auxiliary point restricts on the literal base changes of the open models. -/
theorem exists_iso_of_matched_residue_sections
    {A S C D X Y : Scheme} (s : S ⟶ A) (c : C ⟶ A) (d : D ⟶ A)
    (i : X ⟶ C) (j : Y ⟶ D) [IsOpenImmersion i] [IsOpenImmersion j]
    (m : A ⟶ C) (n : A ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hx : (Set.range i)ᶜ = Set.range m) (hy : (Set.range j)ᶜ = Set.range n)
    (W : pullback s c ≅ pullback s d)
    (hW : chosenPlaceResidueSection s c m hm ≫ W.hom = chosenPlaceResidueSection s d n hn) :
    ∃ H : pullback s (i ≫ c) ≅ pullback s (j ≫ d),
      coefficientModelMap s c i ≫ W.hom = H.hom ≫ coefficientModelMap s d j := by
  let u := coefficientModelMap s c i
  let v := coefficientModelMap s d j
  have : IsOpenImmersion u := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback s c i).flip inferInstance
  have : IsOpenImmersion v := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback s d j).flip inferInstance
  have hRange : Set.range (u ≫ W.hom) = Set.range v := by
    apply compl_injective
    have hbij : Function.Bijective W.hom := W.hom.homeomorph.bijective
    change (Set.range (W.hom ∘ coefficientModelMap s c i))ᶜ =
      (Set.range (coefficientModelMap s d j))ᶜ
    rw [Set.range_comp, ← Set.image_compl_eq hbij, residueSection_complement_range s c i m hm hx,
      residueSection_complement_range s d j n hn hy, ← hW]
    exact (Set.range_comp W.hom (chosenPlaceResidueSection s c m hm)).symm
  exact ⟨IsOpenImmersion.isoOfRangeEq (u ≫ W.hom) v hRange,
    (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hRange).symm⟩

end AnabelianGeometry.WeightFiltration
