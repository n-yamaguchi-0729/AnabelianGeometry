/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaFamily

/-! # A common coefficient ring for the literal finite étale parameter family -/

public section

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Choose one coefficient ring for every permutation of the markings. The
literal equation quotient for each permutation is of finite type and has
finite étale generic fibre. -/
theorem exists_fg_finiteEtale_literalMarkedDeltaFamily
    (K L : Type) [Field K] [Field L] [IsAlgClosed L] [algKL : Algebra K L]
    (R : Subalgebra ℤ K) (hR : R.FG) [IsFractionRing R K]
    [algRL : Algebra R L]
    [towerRKL : @IsScalarTower R K L
      (inferInstance : Algebra R K).toSMul algKL.toSMul algRL.toSMul]
    {P : Type} [Finite P] (A B AK BK AL BL I J CA CB MA MB : P → Type)
    [∀ τ, CommRing (A τ)] [∀ τ, CommRing (B τ)]
    [∀ τ, CommRing (AK τ)] [∀ τ, CommRing (BK τ)]
    [∀ τ, CommRing (AL τ)] [∀ τ, CommRing (BL τ)]
    [∀ τ, Algebra R (A τ)] [∀ τ, Algebra R (B τ)]
    [algRAL : ∀ τ, Algebra R (AL τ)] [algRBL : ∀ τ, Algebra R (BL τ)]
    [algLAL : ∀ τ, Algebra L (AL τ)] [algLBL : ∀ τ, Algebra L (BL τ)]
    [towerAL : ∀ τ, @IsScalarTower R L (AL τ) algRL.toSMul (algLAL τ).toSMul (algRAL τ).toSMul]
    [towerBL : ∀ τ, @IsScalarTower R L (BL τ) algRL.toSMul (algLBL τ).toSMul (algRBL τ).toSMul]
    [algRAK : ∀ τ, Algebra R (AK τ)] [algRBK : ∀ τ, Algebra R (BK τ)]
    [algKAK : ∀ τ, Algebra K (AK τ)] [algKBK : ∀ τ, Algebra K (BK τ)]
    [towerAK : ∀ τ, @IsScalarTower R K (AK τ)
      (inferInstance : Algebra R K).toSMul (algKAK τ).toSMul (algRAK τ).toSMul]
    [towerBK : ∀ τ, @IsScalarTower R K (BK τ)
      (inferInstance : Algebra R K).toSMul (algKBK τ).toSMul (algRBK τ).toSMul]
    [∀ τ, Fintype (I τ)] [∀ τ, Fintype (J τ)] [∀ τ, Fintype (CA τ)] [∀ τ, Fintype (CB τ)]
    [∀ τ, Finite (MA τ)] [∀ τ, Finite (MB τ)]
    (a : ∀ τ, I τ → A τ) (b : ∀ τ, J τ → B τ)
    (ra : ∀ τ, Finset (MvPolynomial (I τ) R)) (rb : ∀ τ, Finset (MvPolynomial (J τ) R))
    (u : ∀ τ, CA τ → A τ) (v : ∀ τ, CB τ → B τ)
    (gA : ∀ τ, A τ →ₐ[R] AK τ) (gB : ∀ τ, B τ →ₐ[R] BK τ)
    (hInjectA : ∀ τ, Function.Injective (gA τ)) (hInjectB : ∀ τ, Function.Injective (gB τ))
    (hSpanA : ∀ τ e d, gA τ ((markedIsomFirstAlgebraEquation (a τ) (rb τ) e).coeff d) ∈
      Submodule.span K (Set.range (gA τ ∘ u τ)))
    (hSpanB : ∀ τ e d, gB τ ((markedIsomSecondAlgebraEquation (b τ) (ra τ) e).coeff d) ∈
      Submodule.span K (Set.range (gB τ ∘ v τ)))
    (p : ∀ τ, MA τ → A τ →ₐ[R] R) (q : ∀ τ, MB τ → B τ →ₐ[R] R)
    (ν : ∀ τ, MA τ ≃ MB τ)
    (hGeomA : ∀ τ, MarkedDeltaGeometricChart R L (A τ) (AL τ) (I τ) (CA τ)
      (MA τ) (a τ) (u τ) (ra τ) (p τ))
    (hGeomB : ∀ τ, MarkedDeltaGeometricChart R L (B τ) (BL τ) (J τ) (CB τ)
      (MB τ) (b τ) (v τ) (rb τ) (q τ)) :
    ∃ (S : Subalgebra ℤ K) (hRS : R ≤ S), S.FG ∧ IsFractionRing S K ∧
      let _ : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
      ∃ (cA : ∀ τ, MarkedIsomEquationCoefficients (R := S) (C₀ := CA τ)
          (markedIsomFirstAlgebraEquation
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := A τ) ∘ a τ)
            (markedDeltaCoefficientRelations (S := ↥S) (rb τ))))
        (cB : ∀ τ, MarkedIsomEquationCoefficients (R := S) (C₀ := CB τ)
          (markedIsomSecondAlgebraEquation
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := B τ) ∘ b τ)
            (markedDeltaCoefficientRelations (S := ↥S) (ra τ)))),
        (∀ τ, (cA τ).elements =
          markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := A τ) ∘ u τ) ∧
        (∀ τ, (cB τ).elements =
          markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := B τ) ∘ v τ) ∧
        ∀ τ,
          let D := BoundedMarkedIsomParameterRing
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := A τ) ∘ a τ)
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := B τ) ∘ b τ)
            (markedDeltaCoefficientRelations (S := ↥S) (ra τ))
            (markedDeltaCoefficientRelations (S := ↥S) (rb τ))
            (markedDeltaCoefficientMark ∘ p τ) (markedDeltaCoefficientMark ∘ q τ ∘ ν τ)
            (cA τ) (cB τ)
          Algebra.FiniteType (↥S) D ∧ Module.Finite K (K ⊗[↥S] D) ∧
            Algebra.Etale K (K ⊗[↥S] D) := by
  obtain ⟨S, hRS, hS, hFracS, hCoeffs⟩ :=
    exists_fg_literalMarkedDeltaCoefficients K R hR A B AK BK I J CA CB
      a b ra rb u v gA gB hInjectA hInjectB hSpanA hSpanB
  refine ⟨S, hRS, hS, hFracS, ?_⟩
  intro algRS
  obtain ⟨cA, cB, hcA, hcB⟩ := hCoeffs
  refine ⟨cA, cB, hcA, hcB, fun τ => ?_⟩
  let algSK : Algebra S K := inferInstance
  let algSL : Algebra S L := ((algebraMap K L).comp (algebraMap S K)).toAlgebra
  let : Algebra S L := algSL
  let : @IsScalarTower S K L algSK.toSMul algKL.toSMul algSL.toSMul :=
    @IsScalarTower.of_algebraMap_eq' S K L _ _ _ algSK algKL algSL rfl
  let : @IsScalarTower R S L algRS.toSMul algSL.toSMul algRL.toSMul :=
    @IsScalarTower.of_algebraMap_eq R S L _ _ _ algRS algSL algRL (fun z => by
      exact @IsScalarTower.algebraMap_apply R K L _ _ _ _ algKL algRL towerRKL z)
  have hEtale := literalMarkedDelta_finiteEtale (K := K) (S := (↥S))
    (a τ) (b τ) (u τ) (v τ) (ra τ) (rb τ) (p τ) (q τ) (ν τ)
    (hGeomA τ) (hGeomB τ) (cA τ) (cB τ) (hcA τ) (hcB τ)
  exact ⟨inferInstance, hEtale⟩

end AnabelianGeometry.WeightFiltration
