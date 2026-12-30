/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldBoundarySections
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # A split finite unramified family over an open neighbourhood -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AnabelianGeometry.WeightFiltration

private theorem isOpen_range_unramified_section
    {X B : Scheme} (f : X ⟶ B) [FormallyUnramified f] [LocallyOfFiniteType f]
    (s : B ⟶ X) (hs : s ≫ f = 𝟙 B) : IsOpen (Set.range s) := by
  let a : X ⟶ pullback f f :=
    pullback.lift (𝟙 X) (f ≫ s) (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
  have ha₁ : a ≫ pullback.fst f f = 𝟙 X := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd f f = f ≫ s := pullback.lift_snd _ _ _
  have hdiag : s ≫ a = s ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simp only [Category.assoc, ha₁, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, ha₂, ← Category.assoc, hs, Category.id_comp,
        Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have hr : (Set.range s) = a ⁻¹' Set.range (pullback.diagonal f) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨s z, (congrArg (fun g : B ⟶ pullback f f => g z) hdiag).symm⟩
    · rintro ⟨z, hz⟩
      have hx : z = x := by
        have h := congrArg (pullback.fst f f) hz
        change ((pullback.diagonal f) ≫ pullback.fst f f) z = (a ≫ pullback.fst f f) x at h
        rwa [pullback.diagonal_fst, ha₁] at h
      have h := congrArg (pullback.snd f f) hz
      change ((pullback.diagonal f) ≫ pullback.snd f f) z = (a ≫ pullback.snd f f) x at h
      rw [pullback.diagonal_snd, ha₂, hx] at h
      exact ⟨f x, h.symm⟩
  rw [hr]
  exact (pullback.diagonal f).isOpenEmbedding.isOpen_range.preimage a.continuous

/-- A finite unramified scheme with generically disjoint sections exhausting
its generic fiber has the same section labels on every fiber of a principal
open neighbourhood. This applies to a split finite scheme of isomorphisms. -/
theorem exists_principalOpen_fiber_bijective_of_finite_unramified
    {R : Type} [CommRing R] [IsDomain R] {X : Scheme} (f : X ⟶ Spec (.of R))
    [IsFinite f] [FormallyUnramified f]
    {ι : Type} [Finite ι] (s : ι → (Spec (.of R) ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (hinj : Function.Injective (fun i => s i (⊥ : PrimeSpectrum R)))
    (hcover : ∀ x : X, f x = (⊥ : PrimeSpectrum R) → ∃ i, s i (⊥ : PrimeSpectrum R) = x) :
    ∃ d : R, d ≠ 0 ∧ ∀ z : PrimeSpectrum R, d ∉ z.asIdeal →
      Function.Bijective (fun i => (⟨s i z, congrArg (fun g : Spec (.of R) ⟶ Spec (.of R) => g z)
        (hs i)⟩ : {x : X // f x = z})) := by
  obtain ⟨a, ha, hinj'⟩ := exists_nonzero_of_generically_distinct_boundarySections f s hs hinj
  let C : Set X := (⋃ i, Set.range (s i))ᶜ
  have hC : IsClosed C :=
    (isOpen_iUnion fun i => isOpen_range_unramified_section f (s i) (hs i)).isClosed_compl
  have hclosed := f.isClosedMap C hC
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
  have hη : (⊥ : PrimeSpectrum R) ∉ PrimeSpectrum.zeroLocus (I : Set R) := by
    rw [← hI]
    rintro ⟨x, hx, hfx⟩
    obtain ⟨i, hi⟩ := hcover x hfx
    exact hx (Set.mem_iUnion.mpr ⟨i, ⟨(⊥ : PrimeSpectrum R), hi⟩⟩)
  rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.asIdeal_bot, Set.not_subset] at hη
  obtain ⟨b, hb, hb0⟩ := hη
  have hb' : b ≠ 0 := fun h => hb0 (h ▸ Ideal.zero_mem _)
  refine ⟨a * b, mul_ne_zero ha hb', fun z hz => ?_⟩
  have hza : a ∉ z.asIdeal := fun h => hz (Ideal.mul_mem_right _ _ h)
  have hzb : b ∉ z.asIdeal := fun h => hz (Ideal.mul_mem_left _ _ h)
  refine ⟨fun _ _ h => hinj' z hza (congrArg Subtype.val h), ?_⟩
  rintro ⟨x, hx⟩
  have hn : x ∉ C := fun hxC => hzb
    ((PrimeSpectrum.mem_zeroLocus _ _).mp (hI ▸ ⟨x, hxC, hx⟩) hb)
  have hxU : x ∈ ⋃ i, Set.range (s i) := Classical.not_not.mp hn
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hxU
  have hyz : y = z :=
    (congrArg (fun g : Spec (.of R) ⟶ Spec (.of R) => g y) (hs i)).symm.trans
      ((congrArg f hy).trans hx)
  exact ⟨i, Subtype.ext (hyz ▸ hy)⟩

end AnabelianGeometry.WeightFiltration
