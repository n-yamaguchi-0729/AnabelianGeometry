/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.ConstructibleGenericOpen
public import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Spreading a finite section cover away from an open subscheme -/

public section

open CategoryTheory TopologicalSpace Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- If the complement of an open is covered on the generic fibre by
finitely many sections, then every field point in the complement factors
through such a section over one principal neighbourhood of the generic point. -/
theorem exists_nonzero_fieldPoint_outside_eq_section
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [LocallyOfFinitePresentation f] [QuasiCompact f] [IsSeparated f]
    (W : X.Opens) {I : Type*} [Finite I]
    (s : I → (Spec (.of R) ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _)
    (hCover : ∀ x : X, f x = (⊥ : PrimeSpectrum R) → x ∉ W → ∃ i, x ∈ Set.range (s i)) :
    ∃ r : R, r ≠ 0 ∧ ∀ {κ : Type u} [Field κ] (p : Spec (.of κ) ⟶ X),
      r ∉ (f (p (IsLocalRing.closedPoint κ)) : PrimeSpectrum R).asIdeal →
      p (IsLocalRing.closedPoint κ) ∉ W → ∃ i, p = (p ≫ f) ≫ s i := by
  have : IsNoetherian X := LocallyOfFiniteType.isNoetherian f
  have hClosed (i : I) : IsClosedImmersion (s i) := by
    have : IsClosedImmersion (s i ≫ f) := by rw [hs]; infer_instance
    exact IsClosedImmersion.of_comp (s i) f
  have : ∀ i, IsClosedImmersion (s i) := hClosed
  let Z := ⋃ i, Set.range (s i)
  have hZ : IsConstructible Z := IsConstructible.iUnion fun i ↦ by
    rw [← Set.image_univ]
    exact (s i).isConstructible_image IsConstructible.univ
  have hW := (NoetherianSpace.isCompact (W : Set X)).isConstructible W.isOpen
  have hη : IsGenericPoint (⊥ : PrimeSpectrum R) Set.univ := by
    exact genericPoint_eq_bot_of_affine (CommRingCat.of R) ▸
      genericPoint_spec (Spec (.of R))
  have havoid : (⊥ : PrimeSpectrum R) ∉ f '' ((W : Set X) ∪ Z)ᶜ := by
    rintro ⟨x, hx, hxη⟩
    exact hx (Or.inr (Set.mem_iUnion.mpr (hCover x hxη (fun h => hx (Or.inl h)))))
  obtain ⟨U, hηU, hU⟩ := f.exists_generic_open_disjoint_image (hW.union hZ).compl hη havoid
  obtain ⟨_, ⟨r, rfl⟩, hr, hrU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp U.isOpen _ hηU
  have hne : r ≠ 0 := fun h => hr (h ▸ Ideal.zero_mem _)
  refine ⟨r, hne, ?_⟩
  intro κ hκ p hp hW'
  have hmem : p (IsLocalRing.closedPoint κ) ∈ Z := by
    by_contra hn
    exact Set.disjoint_left.mp hU (hrU hp)
      ⟨_, fun h => h.elim hW' hn, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  have hRange : Set.range p ⊆ Set.range (s i) := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (IsLocalRing.closedPoint κ)]
    exact hi
  obtain ⟨q, hq⟩ := IsClosedImmersion.exists_lift_of_isReduced_of_range_subset (s i) p hRange
  have hbase : q = p ≫ f := by rw [← hq, Category.assoc, hs, Category.comp_id]
  exact ⟨i, hq.symm.trans (congrArg (fun v => v ≫ s i) hbase)⟩

end AlgebraicGeometry.Scheme.Hom
