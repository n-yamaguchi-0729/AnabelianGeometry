/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointFibreRank

/-! # Comparing the cardinalities of fibres in equal dimension -/

public section

open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry.PointFibre

open Scheme.TwoAffineOpenCover

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {K : Type u} [Field K]
  [IsAlgClosed K] (s : X ⟶ Spec (.of K)) (t : Y ⟶ Spec (.of K))
  (f : X ⟶ Y)

/-- A finite nonempty fibre with trivial tangent kernels attains the largest
possible number of points. The other finite nonempty fibres attain it precisely
when they too have trivial tangent kernels. -/
theorem card_compare (n : ℕ) [IsProper s] [IsProper t]
    [SmoothOfRelativeDimension n s] [SmoothOfRelativeDimension n t] (hf : f ≫ t = s)
    (y₀ : SchemeHomOver (𝟙 _) t) (hne : Nonempty (Points s f y₀)) (hfin : Finite (Points s f y₀))
    (ht : ∀ x : Points s f y₀, ∀ v : TangentPoints s x.val.val K,
      v.val ≫ f = SquareZero.toBase K K ≫ (x.val.val ≫ f) →
      v.val = SquareZero.toBase K K ≫ x.val.val)
    (y : SchemeHomOver (𝟙 _) t) (hne' : Nonempty (Points s f y)) (hfin' : Finite (Points s f y)) :
    Nat.card (Points s f y) ≤ Nat.card (Points s f y₀) ∧
      (Nat.card (Points s f y) = Nat.card (Points s f y₀) ↔
        ∀ x : Points s f y, ∀ v : TangentPoints s x.val.val K,
          v.val ≫ f = SquareZero.toBase K K ≫ (x.val.val ≫ f) →
          v.val = SquareZero.toBase K K ≫ x.val.val) := by
  have : IsProper (f ≫ t) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f t
  have : Smooth s := SmoothOfRelativeDimension.smooth n s
  have : Smooth t := SmoothOfRelativeDimension.smooth n t
  have hd := dense_of_finite_fibre s f n hf y₀
  rw [(card_eq_degree_iff s t f hf hd y₀).2.mpr ht]
  exact card_eq_degree_iff s t f hf hd y

end AlgebraicGeometry.PointFibre
