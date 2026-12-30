/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MatchedCompletePencilField
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MatchedCompletePencils

/-! # Semilinear reconstruction over an algebraic closure of a finite field -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicCurve.Divisor

namespace AnabelianGeometry.FiniteField

/-- A principal-divisor correspondence with a geometric curve of genus
at least two over a finite field is induced by a semilinear isomorphism.
The given bijection of places is realized at every place. -/
theorem exists_highGenus_fieldEquiv_of_principal
    {k K F G : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [Field G] [Algebra K G] [IsCurveOver K G] [Algebra.EssFiniteType K G]
    (M : CurveModel K F) {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (π : M.C ≅ Limits.pullback c (specMap k K))
    (hπ : π.hom ≫ Limits.pullback.snd c (specMap k K) = M.toBase)
    (hg : 2 ≤ genusFF K F) (e : Place K F ≃ Place K G)
    (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal) :
    ∃ (σ : K ≃+* K) (ψ : F ≃+* G),
      (∀ a, ψ (algebraMap K F a) = algebraMap K G (σ a)) ∧
      ∀ P z, (e P).ord (ψ z) = P.ord z := by
  obtain ⟨D, E, x, y, σ, hD, hℓ, hxD, hx, hE, hℓ', hyE, hy, hv⟩ :=
    exists_matched_complete_pencils M c π hπ hg e he
  obtain ⟨ψ, hc, -, ho⟩ :=
    exists_ringEquiv_of_matched_complete_pencils hg e he σ hD hℓ hxD hx hE hℓ' hyE hy hv
  exact ⟨σ, ψ, hc, ho⟩

end AnabelianGeometry.FiniteField
