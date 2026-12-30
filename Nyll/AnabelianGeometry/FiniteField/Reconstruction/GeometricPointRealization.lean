/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace

/-! # Semilinear realization of a map on the geometric points of two original schemes -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace EtaleFundamentalGroups.Tame

/-- A bijection of geometric points is induced by an isomorphism of the geometric
pullbacks with its coefficient automorphism. The coefficient automorphism acts
covariantly on points and compensates for the base map of the isomorphism. -/
@[expose] def GeometricPointRealization
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] {X₁ X₂ : Scheme.{u}}
    (p₁ : X₁ ⟶ Spec (.of k)) (p₂ : X₂ ⟶ Spec (.of k))
    (w : (Over.mk (Spec.algebraMap k κ) ⟶ Over.mk p₁) ≃
      (Over.mk (Spec.algebraMap k κ) ⟶ Over.mk p₂)) : Prop :=
  let s := Spec.algebraMap k κ
  ∃ (σ : κ ≃+* κ) (f : Limits.pullback s p₁ ≅ Limits.pullback s p₂),
    (f.hom ≫ Limits.pullback.fst s p₂ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
      Limits.pullback.fst s p₁) ∧
    ∀ P, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      (originalGeometricRationalPointEquiv p₁ P).val ≫ f.hom =
      (originalGeometricRationalPointEquiv p₂ (w P)).val

end EtaleFundamentalGroups.Tame
