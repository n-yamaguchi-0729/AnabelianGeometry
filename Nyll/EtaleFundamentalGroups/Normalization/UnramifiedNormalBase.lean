/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

public import Nyll.EtaleFundamentalGroups.Normalization.EtaleDominantQuotient
public import Nyll.SchemeTheory.Normalization.Normal
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Unramified.LocalStructure
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.UnibranchConnected
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties

/-!
# Dominant unramified domains over normal domains

A faithful unramified domain over a normal domain gives a morphism of spectra
whose unique irreducible component dominates the base. The base is
geometrically unibranch, so the scheme morphism is étale by Stacks Project,
Tag 0GS9.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace EtaleFundamentalGroups

universe u

/-- An irreducible source has just one component, so dominance supplies
the component hypothesis of the Stacks unibranch criterion. -/
theorem etale_of_dominant_unramified
    {X Y : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] [FormallyUnramified f] [LocallyOfFiniteType f] :
    Etale f := by
  have : IsNormal X := IsNormalIntegral.isNormal X
  have : Unramified f :=
    (unramified_iff_locallyOfFiniteType_and_formallyUnramified f).mpr
      ⟨inferInstance, inferInstance⟩
  apply etale_of_unramified_of_dominant_component f isGeometricallyUnibranch_of_isNormal
  refine ⟨⟨Set.univ, ?_⟩, ?_⟩
  · simp only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
  · simpa only [Set.image_univ] using f.denseRange.closure_range

/-- An unramified domain faithful over a normal domain is étale.
The affine morphism associated to the algebra is étale by the dominant-component
criterion. -/
theorem etale_of_unramified_of_domain_of_faithful
    {R B : Type u}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B]
    [Algebra.FiniteType R B] [Algebra.FormallyUnramified R B] :
    Algebra.Etale R B := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  have : Unramified (Spec.map φ) :=
    (HasRingHomProperty.Spec_iff (P := @Unramified) (φ := φ)).mpr
      ⟨RingHom.formallyUnramified_algebraMap.mpr inferInstance,
        RingHom.finiteType_algebraMap.mpr inferInstance⟩
  have hdense : DenseRange (Spec.map φ) := by
    change DenseRange (PrimeSpectrum.comap (algebraMap R B))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R B)]
    exact bot_le
  have : IsDominant (Spec.map φ) := ⟨hdense⟩
  obtain ⟨finiteType, formal⟩ :=
    (unramified_iff_locallyOfFiniteType_and_formallyUnramified (Spec.map φ)).mp inferInstance
  exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (etale_of_dominant_unramified (Spec.map φ)))

end EtaleFundamentalGroups
