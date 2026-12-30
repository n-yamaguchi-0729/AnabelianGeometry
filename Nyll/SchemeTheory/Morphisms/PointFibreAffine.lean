/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.PointDimension
public import Nyll.SchemeTheory.Morphisms.PointFibreNeighbourhood
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreDominance

/-! # Finite affine charts and dominance in equal dimension -/

public section

open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry.PointFibre

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K]
  (s : X ⟶ Spec (CommRingCat.of K)) {t : Y ⟶ Spec (CommRingCat.of K)}
  (f : X ⟶ Y)

/-- On a neighbourhood of a finite fibre, choose an affine with affine inverse image
and a finite map of the original section rings. -/
theorem exists_finite_chart [IsAlgClosed K] [LocallyOfFiniteType s] [LocallyOfFiniteType t]
    [IsProper f] (hf : f ≫ t = s) (y : SchemeHomOver (𝟙 _) t) [Finite (Points s f y)] :
    ∃ U : Y.Opens, y.val (IsLocalRing.closedPoint K) ∈ U ∧ IsAffineOpen U ∧
      IsAffineOpen (f ⁻¹ᵁ U) ∧ (f.app U).hom.Finite := by
  obtain ⟨V, hy, hV⟩ := exists_finite_neighbourhood s f hf y
  let z : V := ⟨_, hy⟩
  obtain ⟨W, hw, hz, -⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ (⊤ : V.toScheme.Opens) from trivial)
  refine ⟨V.ι ''ᵁ W, ⟨z, hz, rfl⟩, hw.image_of_isOpenImmersion V.ι, ?_, ?_⟩
  · rw [← image_morphismRestrict_preimage]
    exact (hw.preimage (f ∣_ V)).image_of_isOpenImmersion _
  · have h := (f ∣_ V).finite_app W hw
    rw [← RingHom.finite_respectsIso.cancel_right_isIso _
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f V W)).op),
      ← CommRingCat.hom_comp]
    rw [morphismRestrict_app] at h
    exact h

/-- Calculation of dimension on any nonempty affine open of a smooth integral variety. -/
theorem dimension_sections [IsIntegral X] (n : ℕ) [SmoothOfRelativeDimension n s]
    {U : X.Opens} (hu : IsAffineOpen U) (hne : (U : Set X).Nonempty) :
    ringKrullDim Γ(X, U) = n := by
  have : Smooth s := SmoothOfRelativeDimension.smooth n s
  rw [← topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral s hu hne]
  refine (SmoothOfRelativeDimension.topologicalKrullDim_le s n).antisymm ?_
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  obtain ⟨x, -⟩ := hne
  exact le_iSup_of_le x (SmoothOfRelativeDimension.localKrullDim_eq_over_field s n x).ge

theorem chart_injective [IsIntegral X] [IsIntegral Y] (n : ℕ)
    (t : Y ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension n s]
    [SmoothOfRelativeDimension n t] {U : Y.Opens} (hu : IsAffineOpen U)
    (hv : IsAffineOpen (f ⁻¹ᵁ U)) (hne : ((f ⁻¹ᵁ U) : Set X).Nonempty)
    (hfin : (f.app U).hom.Finite) : Function.Injective (f.app U).hom := by
  have : Nonempty U := ⟨⟨f hne.some, hne.some_mem⟩⟩
  exact Algebra.FiniteFibre.injective_of_finite_of_dim _ hfin
    (dimension_sections t n hu ⟨f hne.some, hne.some_mem⟩)
    (dimension_sections s n hv hne)

end AlgebraicGeometry.PointFibre
