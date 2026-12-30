/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineRootChartDescent
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RelativeCurveChart
public import Mathlib.RingTheory.Smooth.Pi

/-! # Smoothness of a normalization on affine root charts -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The coefficient map into the global sections of an affine étale
neighborhood is itself étale. -/
theorem affineEtaleNeighborhood_structureMap_etale
    {R : Type u} [CommRing R] (V : (Spec (CommRingCat.of R)).Etale) [IsAffine V.left] :
    (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom).Etale := by
  change (V.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).Etale
  apply RingHom.Etale.stableUnderComposition
  · exact RingHom.Etale.of_bijective
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of R)).inv).mp
        inferInstance)
  · exact HasRingHomProperty.appTop (P := @Etale)
      (show V.left ⟶ Spec (CommRingCat.of R) from V.hom) inferInstance

private theorem smooth_pi_rootCharts_of_etale_coordinate
    (B A : Type u) [CommRing B] [IsNoetherianRing B] [CommRing A]
    [Algebra B A] [Algebra B[X] A] [IsScalarTower B B[X] A] [Algebra.Etale B[X] A]
    {I : Type u} [Finite I] (m : I → ℕ) (hm : ∀ i, 0 < m i) :
    Algebra.Smooth B ((i : I) → AdjoinRoot (X ^ m i - C (algebraMap B[X] A X))) := by
  let t := algebraMap B[X] A X
  let D (i : I) := AdjoinRoot (X ^ m i - C t)
  let P := (i : I) → D i
  let : ∀ i : I, Module.Finite A (D i) := fun i ↦
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite _ _ t _ ⟨(hm i).ne'⟩
  let : Module.Finite A P := inferInstanceAs (Module.Finite A ((i : I) → D i))
  let : Algebra.Smooth B B[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv B (Fin 1))
  let : Algebra.Smooth B A := Algebra.Smooth.comp B B[X] A
  have hft : Algebra.FiniteType B P :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let : Algebra.FinitePresentation B P := Algebra.FinitePresentation.of_finiteType.mp hft
  let : Algebra.FormallySmooth B P := (Algebra.FormallySmooth.pi_iff D).mpr fun i ↦ by
    let : Algebra.Smooth B (D i) := smooth_adjoinRoot_of_etale_coordinate B A (m i)
    infer_instance
  exact ⟨inferInstance, inferInstance⟩

/-- The actual affine neighborhood with the lower-degree root charts
is smooth over the original base, via its structure map. -/
theorem smooth_tensorProduct_of_affine_rootCharts
    (B R N : Type u) [CommRing B] [IsNoetherianRing B] [CommRing R] [CommRing N]
    [Algebra B R] [Algebra B[X] R] [IsScalarTower B B[X] R] [Algebra.Etale B[X] R]
    [Algebra R N] (V : (Spec (CommRingCat.of R)).Etale) [IsAffine V.left]
    {I : Type u} [Finite I] (m : I → ℕ) (hm : ∀ i, 0 < m i) :
    let A := Γ(V.left, ⊤)
    let f := (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom)
    let : Algebra R A := f.toAlgebra
    let : Algebra B A := (f.comp (algebraMap B R)).toAlgebra
    Nonempty ((A ⊗[R] N) ≃ₐ[A] ((i : I) → AdjoinRoot
      (X ^ m i - C (algebraMap R A (algebraMap B[X] R X))))) →
    Algebra.Smooth B (A ⊗[R] N) := by
  intro A f hRA hBA
  rintro ⟨e⟩
  let : Algebra B[X] A := (f.comp (algebraMap B[X] R)).toAlgebra
  let : IsScalarTower B B[X] A := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change f (algebraMap B R r) = f (algebraMap B[X] R (algebraMap B B[X] r))
    rw [IsScalarTower.algebraMap_apply B B[X] R]
  have hf : f.Etale := affineEtaleNeighborhood_structureMap_etale V
  let : Algebra.Etale B[X] A := by
    apply RingHom.etale_algebraMap.mp
    change (f.comp (algebraMap B[X] R)).Etale
    apply RingHom.Etale.stableUnderComposition
    · exact RingHom.etale_algebraMap.mpr inferInstance
    · exact hf
  let : Algebra.Smooth B ((i : I) → AdjoinRoot (X ^ m i - C (algebraMap B[X] A X))) :=
    smooth_pi_rootCharts_of_etale_coordinate B A m hm
  exact Algebra.Smooth.of_equiv (e.symm.restrictScalars B)

end EtaleFundamentalGroups.Kummer
