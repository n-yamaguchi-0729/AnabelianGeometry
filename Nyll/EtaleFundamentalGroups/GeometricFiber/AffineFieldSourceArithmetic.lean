/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverArithmeticLifts

/-!
# Original arithmetic labels at an affine field source

The canonical pointed identification of the affine geometric point retains
the literal restriction to the prescribed constant closure. These formulas
are independent of a Kummer or Lang cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k F κ Ω : Type u) [Field k] [Finite k] [Field F] [Field κ] [Field Ω]
  [Algebra k F] [Algebra k κ] [Algebra k Ω] [Algebra F Ω] [Algebra κ Ω]
  [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsSepClosure k κ] [IsSepClosure F Ω] [IsSepClosed Ω]

/-- Point transport in the original field-source map introduces no change
in its literal constant label over a finite ground field. -/
theorem pointedFieldSource_arithmetic_restriction
    {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
    (xi : Spec (.of Ω) ⟶ X) (hxi : ξ F Ω ≫ j = xi)
    (hbase : xi ≫ c = ξ k Ω) (σ : Gal(Ω/F)) :
    arithmeticFundamentalGroupHom k κ c xi
      (pointedFundamentalGroupHom j (ξ F Ω) xi hxi
        (suppliedGaloisEquivFundamentalGroup F Ω σ)) =
      (σ.restrictScalars k).restrictNormal κ := by
  subst xi
  have hσ : pointedFundamentalGroupHom j (ξ F Ω) (ξ F Ω ≫ j) rfl
        (suppliedGaloisEquivFundamentalGroup F Ω σ) =
      fieldSourceAbsoluteGaloisHom F Ω j σ := rfl
  exact (congrArg
    (fun a : π₁ᵉᵗ(ξ F Ω ≫ j) => arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j) a)
    hσ).trans (fieldSource_arithmetic_restriction_of_finite_base k F κ Ω c j hbase σ)

/-- The pointed source homomorphism retains the original constant label
before the target scheme is specialized to an affine spectrum. -/
theorem pointedFieldSourceHom_arithmetic_restriction
    {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
    (xi : Spec (.of Ω) ⟶ X) (hxi : ξ F Ω ≫ j = xi)
    (hbase : xi ≫ c = ξ k Ω) (σ : Gal(Ω/F)) :
    arithmeticFundamentalGroupHom k κ c xi (pointedFieldSourceHom j xi hxi σ) =
      (σ.restrictScalars k).restrictNormal κ := by
  exact (congrArg
    (fun a : π₁ᵉᵗ(xi) => arithmeticFundamentalGroupHom k κ c xi a)
    (pointedFieldSourceHom_apply j xi hxi σ)).trans
      (pointedFieldSource_arithmetic_restriction k F κ Ω c j xi hxi hbase σ)

/-- The native affine field-source map has its literal original constant
label, independently of the finite cover subsequently tested. -/
theorem affineFieldSource_arithmetic_restriction
    (R : Type u) [CommRing R] [IsDomain R] [Algebra k R] [Algebra R F] [Algebra R Ω]
    [IsScalarTower k R Ω] [IsScalarTower R F Ω] (σ : Gal(Ω/F)) :
    arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R)
      (Spec.algebraMap R Ω) (affineFieldSourceHom R F Ω σ) =
      (σ.restrictScalars k).restrictNormal κ := by
  have hbase : Spec.algebraMap R Ω ≫ Spec.algebraMap k R = ξ k Ω := by
    change Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : k →+* Ω => Spec.map (CommRingCat.ofHom f))
      (IsScalarTower.algebraMap_eq k R Ω).symm
  have hσ : affineFieldSourceHom R F Ω σ =
      pointedFieldSourceHom (F := F) (Ω := Ω) (X := Spec (.of R))
        (Spec.algebraMap R F) (Spec.algebraMap R Ω)
        (affineFieldSource_comp R F Ω) σ := rfl
  have h := pointedFieldSourceHom_arithmetic_restriction k F κ Ω
    (Spec.algebraMap k R) (Spec.algebraMap R F) (Spec.algebraMap R Ω)
    (affineFieldSource_comp R F Ω) hbase σ
  exact (congrArg
    (fun a : π₁ᵉᵗ(Spec.algebraMap R Ω) =>
      arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R) (Spec.algebraMap R Ω) a)
    hσ).trans h

end AlgebraicGeometry.FiniteEtale
