/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.AffineChartCoefficientTensor
public import Mathlib.RingTheory.Flat.Basic

/-! # Injectivity for scalar maps of affine charts -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover
open scoped TensorProduct

namespace AlgebraicGeometry

/-- A flat affine chart embeds into its literal coefficient-extension chart
when the coefficient homomorphism is injective. -/
theorem affineChartPullbackAlgHom_injective_of_flat
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme} (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of S))
    [Flat c] [LocallyOfFiniteType c]
    (φ : Y ⟶ X) (hφ : IsPullback φ d c (Spec.algebraMap R S))
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : V = φ ⁻¹ᵁ U)
    (hinj : Function.Injective (algebraMap R S)) :
    Function.Injective (affineChartPullbackAlgHom c d φ hφ.w U V hV.le) := by
  let : Algebra R Γ(X, U) := algebraOfHom c U
  let : Algebra S Γ(Y, V) := algebraOfHom d V
  obtain ⟨hFlat, _⟩ := affineChartSections_flat_finiteType c U hU
  let : Module.Flat R Γ(X, U) := hFlat
  obtain ⟨_, e, he⟩ := exists_affineChartTensorEquiv_of_isPullback c d φ hφ U hU V hV
  have hInc : Function.Injective
      (Algebra.TensorProduct.includeRight : Γ(X, U) →ₐ[R] S ⊗[R] Γ(X, U)) :=
    Algebra.TensorProduct.includeRight_injective hinj
  intro x y hxy
  apply hInc
  apply e.injective
  exact (he x).trans (hxy.trans (he y).symm)

/-- Independence of a complete normalized family on the generic chart
implies independence on the integral chart, including a valuation stage. -/
theorem affineChartPullback_linearIndependent_of_generic
    {R S J : Type} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme} (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of S))
    (φ : Y ⟶ X) (hφ : φ ≫ c = d ≫ Spec.algebraMap R S)
    (U : X.Opens) (V : Y.Opens) (hV : V ≤ φ ⁻¹ᵁ U)
    (hinj : Function.Injective (algebraMap R S)) (b : J → Γ(X, U)) :
    let _ : Algebra R Γ(X, U) := algebraOfHom c U
    let _ : Algebra S Γ(Y, V) := algebraOfHom d V
    LinearIndependent S (fun j => φ.appLE U V hV (b j)) → LinearIndependent R b := by
  intro algR algS hIndependent
  let : Algebra R Γ(Y, V) := ((algebraMap S Γ(Y, V)).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S Γ(Y, V) := IsScalarTower.of_algebraMap_eq' rfl
  let f := affineChartPullbackAlgHom c d φ hφ U V hV
  have hCoeff : Function.Injective (fun r : R => r • (1 : S)) := by
    simpa only [Algebra.smul_def, mul_one] using hinj
  exact LinearIndependent.of_comp f.toLinearMap (hIndependent.restrict_scalars hCoeff)

end AlgebraicGeometry
