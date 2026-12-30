/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPowerMap
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPowerTangent

/-! # The rows of the differential on a power -/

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

theorem abelMatrix_tangent_proj (v : TangentPoints X.base x.val K) (j : B) :
    v.val ≫ φ ≫ (Y.proj j).val = (RelativeGroupLaw.AlgPoints.toPoint
      (∑ i, n j i • abelTangentPoint G hc aj (X.tangentEquiv x v i))).val := by
  let y : SchemeHomOver (SquareZero.toBase K K) X.base := ⟨v.val, v.property.1⟩
  exact X.abelMatrix_proj_algPoints Y G hc aj n (A := DualNumber K) rfl y
    (fun i => abelTangentPoint G hc aj (X.tangentEquiv x v i)) (fun _ => rfl) j

/-- Equality of two images under the differential is tested in the
additive groups of dual-number points, one row at a time. -/
theorem abelMatrix_tangent_eq_iff (v w : TangentPoints X.base x.val K) :
    v.val ≫ φ = w.val ≫ φ ↔ ∀ j,
      (∑ i, n j i • abelTangentPoint G hc aj (X.tangentEquiv x v i)) =
        ∑ i, n j i • abelTangentPoint G hc aj (X.tangentEquiv x w i) := by
  constructor
  · intro he j
    apply RelativeGroupLaw.AlgPoints.toPoint_injective
    apply Subtype.ext
    rw [← X.abelMatrix_tangent_proj, ← X.abelMatrix_tangent_proj, ← Category.assoc, he,
      Category.assoc]
  · intro he
    apply Y.hom_ext (t := SquareZero.toBase K K)
    · rw [Category.assoc, (X.abelMatrix Y G hc aj n).property, v.property.1]
    · rw [Category.assoc, (X.abelMatrix Y G hc aj n).property, w.property.1]
    intro j
    rw [Category.assoc, Category.assoc, X.abelMatrix_tangent_proj, X.abelMatrix_tangent_proj,
      he j]

end AlgebraicGeometry.SchemePower
