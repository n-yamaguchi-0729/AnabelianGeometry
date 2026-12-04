/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.LowAndHigherParameterCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedLowChartTwoStageFunctions
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedHigherFunctionsAcrossStages

/-! # Selected normalized pole bases at the two coefficient stages -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The two properties of the chosen higher basis that are used separately
in the generic and valuation charts. -/
@[expose] def IsHigherPoleBasis
    {K S R I J : Type} [Field K] [CommRing S] [CommRing R]
    [Algebra S K] [Algebra S R]
    {X : Scheme} (c : X ⟶ Spec (.of S)) (s : Spec (.of S) ⟶ X) (hs : s ≫ c = 𝟙 _)
    (U : X.Opens) (eqs : I → MvPolynomial J Γ(X, U)) (degree q : ℕ) :
    let bR := specMap S R
    let cR := pullback.snd c bR
    let IR := markedPoleIdeal (S := R) c s hs degree
    let _ : Module R Γ(IR.invModule, ⊤) := moduleSectionsOfHom cR IR.invModule ⊤
    Module.Basis (Fin q) R Γ(IR.invModule, ⊤) → IR.IsInvertible → Prop := by
  intro bR cR IR modR basis inv
  let XR := pullback c bR
  let UR := IR.supportComplement
  let u i := markedPoleSectionFunction IR inv (basis i)
  exact (∀ (Q : Type) [CommRing Q] [Algebra S Q] [Algebra R Q] [IsScalarTower S R Q],
    let bQ := specMap S Q
    let XQ := pullback c bQ
    let cQ := pullback.snd c bQ
    let IQ := markedPoleIdeal (S := Q) c s hs degree
    let UQ := IQ.supportComplement
    let _ : Module Q Γ(IQ.invModule, ⊤) := moduleSectionsOfHom cQ IQ.invModule ⊤
    ∃ (φ : XQ ⟶ XR) (_hCart : IsPullback φ cQ cR (specMap R Q))
      (_hProj : φ ≫ pullback.fst c bR = pullback.fst c bQ) (hOpen : UQ = φ ⁻¹ᵁ UR)
      (hIQ : IQ.IsInvertible) (basisQ : Module.Basis (Fin q) Q Γ(IQ.invModule, ⊤)),
      ∀ i, markedPoleSectionFunction IQ hIQ (basisQ i) = φ.appLE UR UQ hOpen.le (u i)) ∧
    (let bK := specMap S K
     let XK := pullback c bK
     let cK := pullback.snd c bK
     let πK := pullback.fst c bK
     let IK := markedPoleIdeal (S := K) c s hs degree
     let UK := IK.supportComplement
     ∃ hOpen : UK = πK ⁻¹ᵁ U,
       let _ : Algebra K Γ(XK, UK) := algebraOfHom cK UK
       let _ : Module K Γ(IK.invModule, ⊤) := moduleSectionsOfHom cK IK.invModule ⊤
       ∀ (hI : IK.IsInvertible) (basisK : Module.Basis (Fin q) K Γ(IK.invModule, ⊤)),
         let uK i := markedPoleSectionFunction IK hI (basisK i)
         LinearIndependent K uK ∧
           ∀ e d, πK.appLE U UK hOpen.le ((eqs e).coeff d) ∈ Submodule.span K (Set.range uK))

/-- Retain the actual choice of the higher family and its basis at a stage. -/
structure HigherPoleBasis
    {K S R I J : Type} [Field K] [CommRing S] [CommRing R]
    [Algebra S K] [Algebra S R]
    {X : Scheme} (c : X ⟶ Spec (.of S)) (s : Spec (.of S) ⟶ X) (hs : s ≫ c = 𝟙 _)
    (U : X.Opens) (eqs : I → MvPolynomial J Γ(X, U)) (degree : ℕ) where
  /-- The rank of the chosen higher basis. -/
  rank : ℕ
  /-- The actual basis over the intermediate coefficient ring. -/
  basis :
    let cR := pullback.snd c (specMap S R)
    let IR := markedPoleIdeal (S := R) c s hs degree
    let _ : Module R Γ(IR.invModule, ⊤) := moduleSectionsOfHom cR IR.invModule ⊤
    Module.Basis (Fin rank) R Γ(IR.invModule, ⊤)
  /-- The chosen pole ideal is invertible. -/
  invertible : (markedPoleIdeal (S := R) c s hs degree).IsInvertible
  /-- The same basis controls the generic equations and specializes at any field. -/
  normalized : IsHigherPoleBasis (K := K) c s hs U eqs degree rank basis invertible

/-- Fix the two stages and the normalized bases once, so that generic
rigidity and lifting at a valuation use the same coordinate functions. -/
structure SelectedPoleStage
    {K L M N : Type} [Field K] [Field L] (T : Subalgebra ℤ K) [Algebra T L]
    (X : MarkedDeltaLowIndex N → Scheme) (c : ∀ p, X p ⟶ Spec (.of T))
    [∀ p, IsProper (c p)] [∀ p, SmoothOfRelativeDimension 1 (c p)]
    [∀ p, GeometricallyIntegral (c p)]
    (s : M → ∀ p, Spec (.of T) ⟶ X p) (hs : ∀ m p, s m p ≫ c p = 𝟙 _) where
  /-- The selected pole of the source curve. -/
  pole : M
  /-- The common low pole degree. -/
  degree : ℕ
  /-- The low pole degree is positive. -/
  degree_ne : degree ≠ 0
  /-- The low pole degree suffices on every chosen chart. -/
  lowBound : ∀ p, markedPoleDegreeMinimum (L := L) (c p) ≤ degree
  /-- The coefficient ring where the low generators are normalized. -/
  lowRing : Subalgebra ℤ K
  /-- The first extension comes from the original coefficient ring. -/
  original_le_low : T ≤ lowRing
  /-- Its fraction field is the original number field. -/
  lowFraction : IsFractionRing lowRing K
  /-- The actual normalized low charts. -/
  low :
    let _ : Algebra T lowRing := (Subalgebra.inclusion original_le_low).toRingHom.toAlgebra
    ∀ p, NormalizedLowChart (S := lowRing) (c p) (s pole p) (hs pole p) degree
  /-- The stage where every higher coefficient family is normalized. -/
  higherRing : Subalgebra ℤ K
  /-- The higher stage contains the low stage. -/
  low_le_higher : lowRing ≤ higherRing
  /-- The higher stage is finitely generated. -/
  higherFG : higherRing.FG
  /-- The higher stage also has the original number field as fraction field. -/
  higherFraction : IsFractionRing higherRing K
  /-- The higher degree for each forward or inverse system. -/
  higherDegree : MarkedDeltaEquationSide M N → ℕ
  /-- Every higher degree is positive. -/
  higherDegree_ne : ∀ t, higherDegree t ≠ 0
  /-- The higher basis and its generic and scalar extension properties. -/
  higher :
    let _ : Algebra T lowRing := (Subalgebra.inclusion original_le_low).toRingHom.toAlgebra
    let _ : Algebra lowRing higherRing := (Subalgebra.inclusion low_le_higher).toRingHom.toAlgebra
    let b := specMap T lowRing
    let XS (p : MarkedDeltaLowIndex N) := pullback (c p) b
    let cS (p : MarkedDeltaLowIndex N) := pullback.snd (c p) b
    let sS (p : MarkedDeltaLowIndex N) :=
      markedSectionAfterBaseChange (S := lowRing) (c p) (s pole p) (hs pole p)
    let hsS (p : MarkedDeltaLowIndex N) : sS p ≫ cS p = 𝟙 _ := pullback.lift_snd _ _ _
    let I (p : MarkedDeltaLowIndex N) := Fin (low p).rank
    let H (p : MarkedDeltaLowIndex N) := markedPoleIdeal (c p) (s pole p) (hs pole p) degree
    let A (p : MarkedDeltaLowIndex N) : Type := Γ(XS p, (H p).supportComplement)
    let _ : ∀ p, CommRing (A p) := fun p =>
      inferInstanceAs (CommRing Γ(XS p, (H p).supportComplement))
    let _ : ∀ p, Algebra lowRing (A p) := fun p => algebraOfHom (cS p) (H p).supportComplement
    let a (p : MarkedDeltaLowIndex N) (i : I p) : A p :=
      markedPoleSectionFunction (H p) (low p).invertible ((low p).basis i)
    let r (p : MarkedDeltaLowIndex N) := (low p).relations
    let side (t : MarkedDeltaEquationSide M N) := markedDeltaEquationSide_chart pole t
    ∀ t : MarkedDeltaEquationSide M N,
      HigherPoleBasis (K := K) (R := ↥higherRing) (cS (side t)) (sS (side t))
        (hsS (side t)) (H (side t)).supportComplement
        (markedDeltaEquationSide_polynomials pole I A a r t) (higherDegree t)

/-- Choose both coefficient stages with all their normalized bases shared
between the generic finite étale calculation and the valuation lifts. -/
theorem nonempty_selectedPoleStage
    (E L : Type) [Field E] [Field L] [IsAlgClosed L] [CharZero L] [Algebra E L]
    (T : Subalgebra ℤ E) (hT : T.FG) [IsFractionRing T E]
    {C D U V : Scheme} {c : C ⟶ Spec (.of E)} {d : D ⟶ Spec (.of E)}
    {j : U ⟶ C} {i : V ⟶ D} {M N : Type} [Finite M] [Finite N]
    {s : M → (Spec (.of E) ⟶ C)} {t : N → (Spec (.of E) ⟶ D)}
    (C₀ : MarkedOpenModel T c j s) (D₀ : MarkedOpenModel T d i t)
    (hThreeC : 3 ≤ Nat.card M) (hThreeD : 3 ≤ Nat.card N)
    (hPoleC : ∀ m, IsAffineOpen (C₀.marks m).ker.supportComplement ∧
      Nonempty (C₀.marks m).ker.supportComplement)
    (hPoleD : ∀ m, IsAffineOpen (D₀.marks m).ker.supportComplement ∧
      Nonempty (D₀.marks m).ker.supportComplement) :
    let _ : Algebra T L := ((algebraMap E L).comp (algebraMap T E)).toAlgebra
    let Xlo := markedDeltaLowScheme (N := N) C₀.total D₀.total
    let clo : ∀ p : MarkedDeltaLowIndex N, Xlo p ⟶ Spec (.of T) :=
      markedDeltaLowStructureMap C₀.base D₀.base
    let _ : ∀ p, IsProper (clo p) := fun p => by
      cases p with
      | inl _ => exact C₀.proper
      | inr _ => exact D₀.proper
    let _ : ∀ p, SmoothOfRelativeDimension 1 (clo p) := fun p => by
      cases p with
      | inl _ => exact C₀.smooth
      | inr _ => exact D₀.smooth
    let _ : ∀ p, GeometricallyIntegral (clo p) := fun p => by
      let : Smooth (clo p) := SmoothOfRelativeDimension.smooth 1 (clo p)
      let : GeometricallyConnected (clo p) := by
        cases p with
        | inl _ => exact C₀.connected
        | inr _ => exact D₀.connected
      exact Smooth.geometricallyIntegral_of_geometricallyConnected (clo p)
    Nonempty (SelectedPoleStage (L := L) T Xlo clo
      (fun m => markedDeltaLowPoleSection (C₀.marks m) D₀.marks)
      (fun m => markedDeltaLowPoleSection_comp C₀.base D₀.base
        (C₀.marks m) D₀.marks (C₀.markSection m) D₀.markSection)) := by
  intro algTL Xlo clo proper smooth integral
  obtain ⟨m, n, hn, hMin, S, hTS, _, hFracS, low, _, high⟩ :=
    exists_low_and_higher_parameter_charts E L T hT C₀ D₀
      hThreeC hThreeD hPoleC hPoleD
  obtain ⟨higherDegree, hHigherDegree, R, hSR, hR, hFracR, hBases⟩ := high
  choose rankH basisH hInvH hHigher using hBases
  let : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
  let : Algebra S R := (Subalgebra.inclusion hSR).toRingHom.toAlgebra
  exact ⟨{
    pole := m
    degree := n
    degree_ne := hn
    lowBound := hMin
    lowRing := S
    original_le_low := hTS
    lowFraction := hFracS
    low := low
    higherRing := R
    low_le_higher := hSR
    higherFG := hR
    higherFraction := hFracR
    higherDegree := higherDegree
    higherDegree_ne := hHigherDegree
    higher := fun t => ⟨rankH t, basisH t, hInvH t, hHigher t⟩ }⟩

/-- The common intermediate projection used for the low functions on both
the generic and valuation charts. -/
@[expose] noncomputable def selectedLowProjection
    {T S R : Type} [CommRing T] [CommRing S] [CommRing R]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n : ℕ)
    (low : NormalizedLowChart (S := S) c s hs n) :
    pullback c (specMap T R) ⟶ pullback c (specMap T S) :=
  (exists_normalizedLowChart_twoStageFunctions (R := R) c s hs n low).choose

/-- The chosen projection has the original normalized functions and their
complete base-change comparison. -/
theorem selectedLowProjection_spec
    {T S R : Type} [CommRing T] [CommRing S] [CommRing R]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n : ℕ)
    (low : NormalizedLowChart (S := S) c s hs n) :
    type_of% (exists_normalizedLowChart_twoStageFunctions (R := R) c s hs n low).choose_spec :=
  (exists_normalizedLowChart_twoStageFunctions (R := R) c s hs n low).choose_spec

section Intermediate

variable {T S R : Type} [CommRing T] [CommRing S] [CommRing R]
  [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
  {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c]
  (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n : ℕ)
  (low : NormalizedLowChart (S := S) c s hs n)

local notation "bS" => specMap T S
local notation "bR" => specMap T R
local notation "cS" => pullback.snd c bS
local notation "cR" => pullback.snd c bR
local notation "gR" => selectedLowProjection (R := R) c s hs n low

/-- The chosen intermediate projection is the base-change square over the
intermediate ring. -/
theorem selectedLowProjection_isPullback : IsPullback gR cR cS (specMap S R) := by
  obtain ⟨h, _, _, _⟩ := selectedLowProjection_spec (R := R) c s hs n low
  exact h

/-- The low pole complements are compared using the same chosen map. -/
theorem selectedLowProjection_open :
    (markedPoleIdeal (S := R) c s hs n).supportComplement =
      gR ⁻¹ᵁ (markedPoleIdeal (S := S) c s hs n).supportComplement := by
  obtain ⟨_, _, h, _⟩ := selectedLowProjection_spec (R := R) c s hs n low
  exact h

/-- The actual low functions at the intermediate stage. -/
@[expose] def selectedLowFunctions :
    let H := markedPoleIdeal (S := R) c s hs n
    Fin low.rank → Γ(pullback c bR, H.supportComplement) := by
  intro H i
  let H₀ := markedPoleIdeal (S := S) c s hs n
  exact (gR).appLE H₀.supportComplement H.supportComplement
    (selectedLowProjection_open (R := R) c s hs n low).le
    (markedPoleSectionFunction H₀ low.invertible (low.basis i))

/-- The higher pole complement on the iterated model is identified with
the low complement using the same chosen intermediate projection. -/
theorem selectedHigherProjection_open
    (m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    let sS := markedSectionAfterBaseChange (S := S) c s hs
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let H := markedPoleIdeal (S := R) cS sS hsS m
    let h := selectedLowProjection_isPullback (R := R) c s hs n low
    h.isoPullback.hom ⁻¹ᵁ H.supportComplement =
      (markedPoleIdeal (S := R) c s hs n).supportComplement := by
  intro sS hsS H h
  obtain ⟨hOpen, _, _⟩ := exists_iteratedHigherToLowChartAlgEquiv
    c s hs n m hn hm gR h (selectedLowProjection_open (R := R) c s hs n low)
  exact hOpen

/-- The higher functions transported to the very same chart as the low
generators. -/
@[expose] def selectedHigherFunctions
    (m q : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    let sS := markedSectionAfterBaseChange (S := S) c s hs
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let H := markedPoleIdeal (S := R) cS sS hsS m
    let H₀ := markedPoleIdeal (S := R) c s hs n
    let _ : Module R Γ(H.invModule, ⊤) :=
      moduleSectionsOfHom (pullback.snd cS (specMap S R)) H.invModule ⊤
    H.IsInvertible → Module.Basis (Fin q) R Γ(H.invModule, ⊤) →
      Fin q → Γ(pullback c bR, H₀.supportComplement) := by
  intro sS hsS H H₀ modR inv basis i
  let h := selectedLowProjection_isPullback (R := R) c s hs n low
  exact h.isoPullback.hom.appLE H.supportComplement H₀.supportComplement
    (selectedHigherProjection_open (R := R) c s hs n low m hn hm).ge
    (markedPoleSectionFunction H inv (basis i))

end Intermediate

end AnabelianGeometry.WeightFiltration
