/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenPointTowerGluing

/-! # Equivariance on the geometric points from finite-stage equivariance -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GeneralizedJacobian

namespace EtaleFundamentalGroups.Tame

universe u

variable {k κ : Type u} [Field k] [Finite k] [Field κ] [Algebra k κ] [Algebra.IsAlgebraic k κ]
  {X₁ X₂ : Scheme.{u}} (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [LocallyOfFinitePresentation c₁]
  (B : IntermediateField k κ) [FiniteDimensional k B]

local notation "T[" K "]" => Over.mk (Spec.algebraMap k K)
local notation "O₁" => Over.mk c₁
local notation "O₂" => Over.mk c₂

/-- A geometric point map extending the equivariant maps on a cofinal
family of finite stages commutes with the original action of the coefficients. -/
theorem originalOpenPointEquiv_coefficient
    (e : ∀ (E : IntermediateField k κ), FiniteDimensional k E → B ≤ E →
      (T[E] ⟶ O₁) ≃ (T[E] ⟶ O₂))
    (u : (T[κ] ⟶ O₁) ≃ (T[κ] ⟶ O₂))
    (hu : ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E)
      (P : T[E] ⟶ O₁), u (intermediateFieldPointMap E ≫ P) =
        intermediateFieldPointMap E ≫ e E hE hBE P)
    (he : ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E),
      let _ : FiniteDimensional k E := hE
      let _ : Finite E := Module.finite_of_finite k
      ∀ (γ : Gal(κ/k)) (P : T[E] ⟶ O₁),
        e E hE hBE (originalPointCoefficientMap (γ.restrictNormal E) ≫ P) =
          originalPointCoefficientMap (γ.restrictNormal E) ≫ e E hE hBE P)
    (γ : Gal(κ/k)) (P : T[κ] ⟶ O₁) :
    u (originalPointCoefficientMap γ ≫ P) = originalPointCoefficientMap γ ≫ u P := by
  obtain ⟨E, hE, hBE, Q, _, rfl, _⟩ := exists_finiteIntermediateField_point_pair_above c₁ B P P
  let _ : FiniteDimensional k E := hE
  let _ : Finite E := Module.finite_of_finite k
  let γE := originalPointCoefficientMap (γ.restrictNormal E)
  let γκ := originalPointCoefficientMap γ
  let a := intermediateFieldPointMap E
  have hs : γκ ≫ a = a ≫ γE :=
    originalPointCoefficientMap_comp_intermediateFieldPointMap E γ
  have hpoint {X : Over (Spec (.of k))} (Z : T[E] ⟶ X) :
      γκ ≫ a ≫ Z = a ≫ γE ≫ Z := by
    rw [← Category.assoc, hs, Category.assoc]
  exact (congrArg u (hpoint Q)).trans
    ((hu E hE hBE (γE ≫ Q)).trans
      ((congrArg (a ≫ ·) (he E hE hBE γ Q)).trans
        ((hpoint (e E hE hBE Q)).symm.trans (congrArg (γκ ≫ ·) (hu E hE hBE Q)).symm)))

end EtaleFundamentalGroups.Tame
