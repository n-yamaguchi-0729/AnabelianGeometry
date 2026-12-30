/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMatrixTangent
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentIndependent

/-! # Injectivity of the differential of a matrix of Abel sums -/

public section

universe u

open CategoryTheory NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.SchemePower

variable {K : Type u} [Field K] {C J : Scheme.{u}}
  {c : C ⟶ Spec (.of K)} {f : J ⟶ Spec (.of K)}
  {I B : Type*} [Fintype I] (X : SchemePower c I) (Y : SchemePower f B)
  (G : RelativeGroupLaw K f) (hc : G.IsCommutative)
  (aj : SchemeHomOver c f) (n : B → I → ℤ)
  (x : SchemeHomOver (𝟙 (Spec (.of K))) X.base)

local notation "φ" => Subtype.val (X.abelMatrix Y G hc aj n)

/-- Trivial kernel on the power is equivalent to joint independence of
the rows on the tangent lines of the factors. -/
theorem abelMatrix_injective_iff :
    (∀ v : TangentPoints X.base x.val K, v.val ≫ φ = SquareZero.toBase K K ≫ (x.val ≫ φ) →
      v.val = SquareZero.toBase K K ≫ x.val) ↔
    AbelTangentIndependent G hc aj n (X.points _ x) := by
  have h (v : TangentPoints X.base x.val K) :
      v.val ≫ φ = SquareZero.toBase K K ≫ (x.val ≫ φ) ↔ ∀ j,
        (∑ i, n j i • abelTangentPoint G hc aj (X.tangentEquiv x v i)) =
          ∑ i, n j i • abelTangentPoint G hc aj (tangentConstant (X.points _ x i)) := by
    have hv := X.abelMatrix_tangent_eq_iff Y G hc aj n x v (tangentConstant x)
    rw [tangentEquiv_constant, tangentConstant_val, Category.assoc] at hv
    exact hv
  constructor
  · intro hi u hu
    let v := (X.tangentEquiv x).symm u
    have hv : X.tangentEquiv x v = u := (X.tangentEquiv x).apply_symm_apply u
    have he : v = tangentConstant x :=
      Subtype.ext (hi v ((h v).mpr (by rw [hv]; exact hu)))
    rw [← hv, he, tangentEquiv_constant]
    exact fun _ => rfl
  · intro hi v hv
    have he : v = tangentConstant x := by
      apply (X.tangentEquiv x).injective
      rw [tangentEquiv_constant]
      exact funext (hi _ ((h v).mp hv))
    exact congrArg Subtype.val he

end AlgebraicGeometry.SchemePower
