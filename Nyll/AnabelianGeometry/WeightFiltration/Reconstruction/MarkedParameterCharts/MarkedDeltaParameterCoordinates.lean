/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaFiniteEtaleFamily

/-! # The exact marked parameter equations -/

public section

noncomputable section

open MvPolynomial

namespace AnabelianGeometry.WeightFiltration

open scoped TensorProduct

/-- Chosen low generators, relations, higher functions and mark evaluations
for all matchings, before enlarging their common coefficient ring. -/
structure MarkedDeltaParameterCoordinates (R P : Type) [CommRing R] where
  /-- The source coordinate rings. -/
  A : P → Type
  /-- The target coordinate rings. -/
  B : P → Type
  /-- The source generator indices. -/
  I : P → Type
  /-- The target generator indices. -/
  J : P → Type
  /-- The source higher function indices. -/
  CA : P → Type
  /-- The target higher function indices. -/
  CB : P → Type
  /-- The retained source labels. -/
  MA : P → Type
  /-- The retained target labels. -/
  MB : P → Type
  /-- The finite source generator index. -/
  [finiteI : ∀ t, Fintype (I t)]
  /-- The finite target generator index. -/
  [finiteJ : ∀ t, Fintype (J t)]
  /-- The finite source higher function index. -/
  [finiteCA : ∀ t, Fintype (CA t)]
  /-- The finite target higher function index. -/
  [finiteCB : ∀ t, Fintype (CB t)]
  /-- The source ring structures. -/
  [ringA : ∀ t, CommRing (A t)]
  /-- The target ring structures. -/
  [ringB : ∀ t, CommRing (B t)]
  /-- The source scalar structures. -/
  [algA : ∀ t, Algebra R (A t)]
  /-- The target scalar structures. -/
  [algB : ∀ t, Algebra R (B t)]
  /-- The exact source low generators. -/
  a : ∀ t, I t → A t
  /-- The exact target low generators. -/
  b : ∀ t, J t → B t
  /-- The source polynomial relations. -/
  ra : ∀ t, Finset (MvPolynomial (I t) R)
  /-- The target polynomial relations. -/
  rb : ∀ t, Finset (MvPolynomial (J t) R)
  /-- The exact source higher functions. -/
  u : ∀ t, CA t → A t
  /-- The exact target higher functions. -/
  v : ∀ t, CB t → B t
  /-- Source evaluations. -/
  p : ∀ t, MA t → A t →ₐ[R] R
  /-- Target evaluations. -/
  q : ∀ t, MB t → B t →ₐ[R] R
  /-- The specified matching of retained labels. -/
  matchMarks : ∀ t, MA t ≃ MB t

/-- The common finite-type and finite étale families obtained from the
specified coordinates. The chosen equations use the same higher functions. -/
@[expose] def HasFiniteEtaleMarkedDeltaParameterFamily
    {K P : Type} [Field K] (R : Subalgebra ℤ K)
    (C : MarkedDeltaParameterCoordinates (↥R) P) :
    let _ : ∀ t, CommRing (C.A t) := C.ringA
    let _ : ∀ t, CommRing (C.B t) := C.ringB
    let _ : ∀ t, Algebra R (C.A t) := C.algA
    let _ : ∀ t, Algebra R (C.B t) := C.algB
    Prop := by
  intro ringA ringB algA algB
  let : ∀ t, Fintype (C.I t) := C.finiteI
  let : ∀ t, Fintype (C.J t) := C.finiteJ
  let : ∀ t, Fintype (C.CA t) := C.finiteCA
  let : ∀ t, Fintype (C.CB t) := C.finiteCB
  exact
    ∃ (S : Subalgebra ℤ K) (hRS : R ≤ S), S.FG ∧ IsFractionRing S K ∧
      let _ : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
      ∃ (cA : ∀ τ, MarkedIsomEquationCoefficients (R := S) (C₀ := C.CA τ)
          (markedIsomFirstAlgebraEquation
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := C.A τ) ∘ C.a τ)
            (markedDeltaCoefficientRelations (S := ↥S) (C.rb τ))))
        (cB : ∀ τ, MarkedIsomEquationCoefficients (R := S) (C₀ := C.CB τ)
          (markedIsomSecondAlgebraEquation
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := C.B τ) ∘ C.b τ)
            (markedDeltaCoefficientRelations (S := ↥S) (C.ra τ)))),
        (∀ τ, (cA τ).elements =
          markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := C.A τ) ∘ C.u τ) ∧
        (∀ τ, (cB τ).elements =
          markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := C.B τ) ∘ C.v τ) ∧
        ∀ τ,
          let D := BoundedMarkedIsomParameterRing
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := C.A τ) ∘ C.a τ)
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := C.B τ) ∘ C.b τ)
            (markedDeltaCoefficientRelations (S := ↥S) (C.ra τ))
            (markedDeltaCoefficientRelations (S := ↥S) (C.rb τ))
            (markedDeltaCoefficientMark ∘ C.p τ)
            (markedDeltaCoefficientMark ∘ C.q τ ∘ C.matchMarks τ)
            (cA τ) (cB τ)
          Algebra.FiniteType (↥S) D ∧ Module.Finite K (K ⊗[↥S] D) ∧
            Algebra.Etale K (K ⊗[↥S] D)

/-- Evaluate the generic certificates for the exact common coordinate family. -/
theorem HasFiniteEtaleMarkedDeltaParameterFamily.of_geometricCharts
    (K L : Type) [Field K] [Field L] [IsAlgClosed L] [algKL : Algebra K L]
    (R : Subalgebra ℤ K) (hR : R.FG) [IsFractionRing R K]
    [algRL : Algebra R L]
    [towerRKL : @IsScalarTower R K L
      (inferInstance : Algebra R K).toSMul algKL.toSMul algRL.toSMul]
    {P : Type} [Finite P] (C : MarkedDeltaParameterCoordinates (↥R) P)
    (AK BK AL BL : P → Type) :
    let _ : ∀ τ, CommRing (C.A τ) := C.ringA
    let _ : ∀ τ, CommRing (C.B τ) := C.ringB
    let _ : ∀ τ, Algebra R (C.A τ) := C.algA
    let _ : ∀ τ, Algebra R (C.B τ) := C.algB
    let _ : ∀ t, Fintype (C.I t) := C.finiteI
    let _ : ∀ t, Fintype (C.J t) := C.finiteJ
    let _ : ∀ t, Fintype (C.CA t) := C.finiteCA
    let _ : ∀ t, Fintype (C.CB t) := C.finiteCB
    ∀ [∀ τ, CommRing (AK τ)] [∀ τ, CommRing (BK τ)]
    [∀ τ, CommRing (AL τ)] [∀ τ, CommRing (BL τ)]
    [algRAL : ∀ τ, Algebra R (AL τ)] [algRBL : ∀ τ, Algebra R (BL τ)]
    [algLAL : ∀ τ, Algebra L (AL τ)] [algLBL : ∀ τ, Algebra L (BL τ)]
    [_towerAL : ∀ τ,
      @IsScalarTower R L (AL τ) algRL.toSMul (algLAL τ).toSMul (algRAL τ).toSMul]
    [_towerBL : ∀ τ,
      @IsScalarTower R L (BL τ) algRL.toSMul (algLBL τ).toSMul (algRBL τ).toSMul]
    [algRAK : ∀ τ, Algebra R (AK τ)] [algRBK : ∀ τ, Algebra R (BK τ)]
    [algKAK : ∀ τ, Algebra K (AK τ)] [algKBK : ∀ τ, Algebra K (BK τ)]
    [_towerAK : ∀ τ, @IsScalarTower R K (AK τ)
      (inferInstance : Algebra R K).toSMul (algKAK τ).toSMul (algRAK τ).toSMul]
    [_towerBK : ∀ τ, @IsScalarTower R K (BK τ)
      (inferInstance : Algebra R K).toSMul (algKBK τ).toSMul (algRBK τ).toSMul],
    ∀ (gA : ∀ τ, C.A τ →ₐ[R] AK τ) (gB : ∀ τ, C.B τ →ₐ[R] BK τ)
    (_hInjectA : ∀ τ, Function.Injective (gA τ))
    (_hInjectB : ∀ τ, Function.Injective (gB τ))
    (_hSpanA : ∀ τ e d, gA τ ((markedIsomFirstAlgebraEquation (C.a τ) (C.rb τ) e).coeff d) ∈
      Submodule.span K (Set.range (gA τ ∘ C.u τ)))
    (_hSpanB : ∀ τ e d,
      gB τ ((markedIsomSecondAlgebraEquation (C.b τ) (C.ra τ) e).coeff d) ∈
      Submodule.span K (Set.range (gB τ ∘ C.v τ))),
    ∀ [∀ τ, Finite (C.MA τ)] [∀ τ, Finite (C.MB τ)],
    ∀ (_hGeomA : ∀ τ, MarkedDeltaGeometricChart R L (C.A τ) (AL τ) (C.I τ) (C.CA τ)
      (C.MA τ) (C.a τ) (C.u τ) (C.ra τ) (C.p τ))
    (_hGeomB : ∀ τ, MarkedDeltaGeometricChart R L (C.B τ) (BL τ) (C.J τ) (C.CB τ)
      (C.MB τ) (C.b τ) (C.v τ) (C.rb τ) (C.q τ)),
    HasFiniteEtaleMarkedDeltaParameterFamily R C := by
  intro ringA ringB algA algB finI finJ finCA finCB
    ringAK ringBK ringAL ringBL algRAL algRBL algLAL algLBL
    towerAL towerBL algRAK algRBK algKAK algKBK towerAK towerBK
    gA gB hInjA hInjB hSpanA hSpanB finiteMA finiteMB hGeomA hGeomB
  exact exists_fg_finiteEtale_literalMarkedDeltaFamily K L R hR
    C.A C.B AK BK AL BL C.I C.J C.CA C.CB C.MA C.MB
    C.a C.b C.ra C.rb C.u C.v gA gB hInjA hInjB hSpanA hSpanB
    C.p C.q C.matchMarks hGeomA hGeomB

end AnabelianGeometry.WeightFiltration
