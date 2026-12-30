/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Nyll.SchemeTheory.Modules.Sections.RankAtStalkSectionsEqOne
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.InvertibleModules

/-! # Rank one after base change -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

open scoped TensorProduct

theorem IsInvertible.rankAtStalk_affine_baseChange {X : Scheme.{u}} {M : X.Modules}
    (line : IsInvertible M) (U : X.affineOpens) (A : Type u) [CommRing A] [Algebra Γ(X, U.val) A]
    (q : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (A ⊗[Γ(X, U.val)] Γ(M, U.val)) q = 1 := by
  have := projective_sections_of_locallyTrivial M line.exists_trivialization U
  have := finite_sections_of_locallyTrivial M line.exists_trivialization U
  have : Module.Flat Γ(X, U.val) Γ(M, U.val) := inferInstance
  exact (Module.rankAtStalk_baseChange (R := Γ(X, U.val)) (M := Γ(M, U.val)) q).trans
    (rankAtStalk_sections_eq_one_of_locallyTrivial M line.exists_trivialization U _)

theorem finrank_baseChange_sections_eq_one_of_locallyTrivial
    {X : Scheme.{u}} (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (U : X.affineOpens) (K : Type u) [Field K] [Algebra Γ(X, U.val) K] :
    Module.finrank K (K ⊗[Γ(X, U.val)] Γ(M, U.val)) = 1 := by
  let q : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have line : IsInvertible M := ⟨htriv⟩
  exact (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K)
    (M := K ⊗[Γ(X, U.val)] Γ(M, U.val))) q).symm.trans
      (line.rankAtStalk_affine_baseChange U K q)

end AlgebraicGeometry.Scheme.Modules
