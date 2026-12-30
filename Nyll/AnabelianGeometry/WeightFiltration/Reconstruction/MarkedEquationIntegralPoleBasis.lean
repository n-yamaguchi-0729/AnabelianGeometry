/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedEquationNormalizedPoleBound
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleBasisNormalizedAway

/-! # Integral normalized higher pole bases -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- The finite equations of the chart determine an exponent at which a
normalized integral pole basis can be chosen. Its literal basis in every
scalar fibre is retained, and the actual generic basis is independent and
spans the original equation coefficients. -/
theorem exists_away_integralNormalizedPoleBasis_for_equations
    {R K E V : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [Finite E] {X : Scheme}
    (c : X ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    [Nonempty (markedSectionAfterBaseChange (S := K) c σ hσ).ker.supportComplement]
    (equations : E → MvPolynomial V Γ(X, σ.ker.supportComplement)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ r : R, r ≠ 0 ∧
      let A := Localization.Away r
      let bA := specMap R A
      let XA := pullback c bA
      let cA := pullback.snd c bA
      let IA := (markedSectionAfterBaseChange (S := A) c σ hσ).ker ^ n
      let UA := IA.supportComplement
      let _ : Module A Γ(IA.invModule, ⊤) := moduleSectionsOfHom cA IA.invModule ⊤
      ∃ (q : ℕ) (basisA : Module.Basis (Fin q) A Γ(IA.invModule, ⊤)) (hIA : IA.IsInvertible),
        let u (i : Fin q) := markedPoleSectionFunction IA hIA (basisA i)
        (∀ (S : Type) [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower R A S],
          let bS := specMap R S
          let XS := pullback c bS
          let cS := pullback.snd c bS
          let IS := (markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n
          let US := IS.supportComplement
          let _ : Module S Γ(IS.invModule, ⊤) := moduleSectionsOfHom cS IS.invModule ⊤
          ∃ (φ : XS ⟶ XA)
            (_hφ : IsPullback φ cS cA (specMap A S))
            (_hProjection : φ ≫ pullback.fst c bA = pullback.fst c bS)
            (hOpen : US = φ ⁻¹ᵁ UA) (hIS : IS.IsInvertible)
            (basisS : Module.Basis (Fin q) S Γ(IS.invModule, ⊤)),
            ∀ i, markedPoleSectionFunction IS hIS (basisS i) = φ.appLE UA US hOpen.le (u i)) ∧
        (let bK := specMap R K
         let XK := pullback c bK
         let cK := pullback.snd c bK
         let πK := pullback.fst c bK
         let IK := (markedSectionAfterBaseChange (S := K) c σ hσ).ker ^ n
         let UK := IK.supportComplement
         ∃ hOpen : UK = πK ⁻¹ᵁ σ.ker.supportComplement,
           let _ : Algebra K Γ(XK, UK) := algebraOfHom cK UK
           let _ : Module K Γ(IK.invModule, ⊤) := moduleSectionsOfHom cK IK.invModule ⊤
           ∀ (hI : IK.IsInvertible) (basisK : Module.Basis (Fin q) K Γ(IK.invModule, ⊤)),
             let uK i := markedPoleSectionFunction IK hI (basisK i)
             LinearIndependent K uK ∧
               ∀ e d, πK.appLE σ.ker.supportComplement UK hOpen.le ((equations e).coeff d) ∈
                 Submodule.span K (Set.range uK)) := by
  obtain ⟨n, hn, hGeneric⟩ := exists_marked_equations_normalizedPoleBound (K := K) c σ hσ equations
  obtain ⟨r, hr, q, basisA, hIA, hScalar⟩ := exists_away_normalized_markedPoleBasis c σ hσ n
  refine ⟨n, hn, r, hr, q, basisA, hIA, hScalar, ?_⟩
  intro bK XK cK πK IK UK
  obtain ⟨hOpen, h⟩ := hGeneric
  refine ⟨hOpen, ?_⟩
  intro alg modK hI basisK
  exact h hI basisK

end AnabelianGeometry.WeightFiltration
