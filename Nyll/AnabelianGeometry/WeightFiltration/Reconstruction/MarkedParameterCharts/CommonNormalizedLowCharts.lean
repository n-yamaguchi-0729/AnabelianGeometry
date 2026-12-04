/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.ActualPoleCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonActualMarkedGeneratorsWithFibres
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleSectionEvaluationTower
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedCurveGeometry
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-! # The low-pole presentation family of the literal marked models -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AnabelianGeometry.ArithmeticIsomorphisms
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- The first chart is shared. The other charts are indexed by the distinguished marks
on the target curve. -/
abbrev MarkedDeltaLowIndex (N : Type) := Unit ⊕ N

/-- The chosen proper curve at each low-stage index. -/
def markedDeltaLowScheme {N : Type} (X Y : Scheme) : MarkedDeltaLowIndex N → Scheme
  | .inl _ => X
  | .inr _ => Y

/-- The structure morphism at the chosen low-stage index. -/
def markedDeltaLowStructureMap {R N : Type} [CommRing R] {X Y : Scheme}
    (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of R)) :
    ∀ i : MarkedDeltaLowIndex N, markedDeltaLowScheme X Y i ⟶ Spec (.of R)
  | .inl _ => c
  | .inr _ => d

/-- At each index, the pole is the original marked section. -/
def markedDeltaLowPoleSection {R N : Type} [CommRing R] {X Y : Scheme}
    (s : Spec (.of R) ⟶ X) (t : N → (Spec (.of R) ⟶ Y)) :
    ∀ i : MarkedDeltaLowIndex N, Spec (.of R) ⟶ markedDeltaLowScheme X Y i
  | .inl _ => s
  | .inr j => t j

/-- The selected pole is a section of the selected structure map. -/
theorem markedDeltaLowPoleSection_comp {R N : Type} [CommRing R] {X Y : Scheme}
    (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of R))
    (s : Spec (.of R) ⟶ X) (t : N → (Spec (.of R) ⟶ Y))
    (hs : s ≫ c = 𝟙 _) (ht : ∀ j, t j ≫ d = 𝟙 _) (i : MarkedDeltaLowIndex N) :
    markedDeltaLowPoleSection s t i ≫ markedDeltaLowStructureMap c d i = 𝟙 _ := by
  cases i with
  | inl u => exact hs
  | inr j => exact ht j

/-- The distinguished pole ideal on the literal scalar extension. -/
abbrev markedPoleIdeal
    {T S : Type} [CommRing T] [CommRing S] [Algebra T S] {X : Scheme}
    (c : X ⟶ Spec (.of T)) (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n : ℕ) :=
  (markedSectionAfterBaseChange (S := S) c s hs).ker ^ n

/-- The complete normalized low basis and finite presentation for a single
distinguished section, with the same basis and relation images on every
actual scalar extended chart. -/
structure NormalizedLowChart
    {T S : Type} [CommRing T] [CommRing S] [Algebra T S] {X : Scheme}
    (c : X ⟶ Spec (.of T)) (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n : ℕ) where
  /-- The rank of the normalized low-pole module. -/
  rank : ℕ
  /-- The distinguished ideal is invertible on the chosen model. -/
  invertible : (markedPoleIdeal (S := S) c s hs n).IsInvertible
  /-- A basis of sections in the chosen pole bound. -/
  basis :
    let H := markedPoleIdeal (S := S) c s hs n
    let _ : Module S Γ(H.invModule, ⊤) :=
      moduleSectionsOfHom (pullback.snd c (specMap T S)) H.invModule ⊤
    Module.Basis (Fin rank) S Γ(H.invModule, ⊤)
  /-- The chosen finite generating set for the relations. -/
  relations : Finset (MvPolynomial (Fin rank) S)
  /-- The functions of the pole basis present the affine coordinate ring. -/
  presentation :
    let XS := pullback c (specMap T S)
    let H := markedPoleIdeal (S := S) c s hs n
    let _ : Algebra S Γ(XS, H.supportComplement) :=
      algebraOfHom (pullback.snd c (specMap T S)) H.supportComplement
    let f := (aeval (fun i => markedPoleSectionFunction H invertible (basis i)) :
      MvPolynomial (Fin rank) S →ₐ[S] Γ(XS, H.supportComplement))
    Function.Surjective f ∧ RingHom.ker f.toRingHom = Ideal.span (↑relations : Set _)
  /-- The same generators and relations present every literal scalar extension. -/
  specialise : ∀ (Q : Type) [CommRing Q] [Algebra T Q] [Algebra S Q] [IsScalarTower T S Q],
    let bS := specMap T S
    let bQ := specMap T Q
    let XS := pullback c bS
    let XQ := pullback c bQ
    let cQ := pullback.snd c bQ
    let HS := markedPoleIdeal (S := S) c s hs n
    let HQ := markedPoleIdeal (S := Q) c s hs n
    let US := HS.supportComplement
    let UQ := HQ.supportComplement
    let _ : Module Q Γ(HQ.invModule, ⊤) := moduleSectionsOfHom cQ HQ.invModule ⊤
    let _ : Algebra Q Γ(XQ, UQ) := algebraOfHom cQ UQ
    ∃ (φ : XQ ⟶ XS) (_hCart : IsPullback φ cQ (pullback.snd c bS) (specMap S Q))
      (_hProj : φ ≫ pullback.fst c bS = pullback.fst c bQ)
      (hOpen : UQ = φ ⁻¹ᵁ US) (hHQ : HQ.IsInvertible)
      (basisQ : Module.Basis (Fin rank) Q Γ(HQ.invModule, ⊤)),
      let aQ i := markedPoleSectionFunction HQ hHQ (basisQ i)
      let fQ := (aeval aQ : MvPolynomial (Fin rank) Q →ₐ[Q] Γ(XQ, UQ))
      (∀ i, aQ i = φ.appLE US UQ hOpen.le (markedPoleSectionFunction HS invertible (basis i))) ∧
      Function.Surjective fQ ∧ RingHom.ker fQ.toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap S Q) '' (↑relations : Set _))

/-- A low pole exponent sufficient for the actual geometric tangent rigidity. -/
def markedPoleDegreeMinimum
    {T L : Type} [CommRing T] [Field L] [Algebra T L] {X : Scheme}
    (c : X ⟶ Spec (.of T)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] : ℕ := by
  let b := specMap T L
  let XL := pullback c b
  let cL := pullback.snd c b
  let : IsIntegral XL := SmoothProperCurve.isIntegral_pullback_Spec_field T c b
  let : Algebra L XL.functionField := (baseToFunctionField cL).toAlgebra
  exact 2 * genusFF L XL.functionField

/-- Over the scalar field the other marked sections give points on the pole complement. -/
theorem nonempty_markedPole_fibre
    {T E M : Type} [CommRing T] [Field E] [Algebra T E] [Finite M]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : M → (Spec (.of T) ⟶ X)) (hs : ∀ m, s m ≫ c = 𝟙 _)
    (hDistinct : ∀ z : Spec (.of T), Function.Injective (fun m => s m z))
    (hCard : 3 ≤ Nat.card M) (m : M) :
    Nonempty (markedSectionAfterBaseChange (S := E) c (s m) (hs m)).ker.supportComplement := by
  let : Fintype M := Fintype.ofFinite M
  have hOne : 1 < Fintype.card M := by rw [← Nat.card_eq_fintype_card]; omega
  obtain ⟨m', hne⟩ := Fintype.exists_ne_of_one_lt_card hOne m
  have hDisj := originalMarkedSections_disjoint_ranges c s hs hDistinct m' m hne
  let τ := markedSectionAfterBaseChange (S := E) c (s m') (hs m')
  let σ := markedSectionAfterBaseChange (S := E) c (s m) (hs m)
  let U := (σ.ker ^ (1 : ℕ)).supportComplement
  let z : Spec (.of E) := IsLocalRing.closedPoint E
  have hIn := markedSectionAfterBaseChange_lies_in_poleComplement (S := E)
    c (s m) (s m') (hs m) (hs m') hDisj 1 one_ne_zero
  have hz : z ∈ τ ⁻¹ᵁ U := hIn (show z ∈ (⊤ : (Spec (.of E)).Opens) from trivial)
  have hzU : τ z ∈ U := (Scheme.Hom.mem_preimage τ (x := z) (U := U)).mp hz
  have hU : U = σ.ker.supportComplement :=
    congrArg Scheme.IdealSheafData.supportComplement (pow_one σ.ker)
  exact ⟨⟨τ z, hU ▸ hzU⟩⟩

/-- From the two actual marked models, select one source pole and all right
pole presentations at a common exponent and one common coefficient stage. -/
theorem exists_common_normalizedLowCharts
    (E L : Type) [Field E] [Field L] [Algebra E L]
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
    let _ : ∀ p, IsProper (clo p) := fun p => by cases p with
      | inl _ => exact C₀.proper
      | inr _ => exact D₀.proper
    let _ : ∀ p, SmoothOfRelativeDimension 1 (clo p) := fun p => by cases p with
      | inl _ => exact C₀.smooth
      | inr _ => exact D₀.smooth
    let _ : ∀ p, GeometricallyIntegral (clo p) := fun p => by
      let : Smooth (clo p) := SmoothOfRelativeDimension.smooth 1 (clo p)
      let : GeometricallyConnected (clo p) := by cases p with
        | inl _ => exact C₀.connected
        | inr _ => exact D₀.connected
      exact Smooth.geometricallyIntegral_of_geometricallyConnected (clo p)
    ∃ (m₀ : M) (n : ℕ), n ≠ 0 ∧ (∀ p, markedPoleDegreeMinimum (L := L) (clo p) ≤ n) ∧
      ∃ (S : Subalgebra ℤ E) (hTS : T ≤ S), S.FG ∧ IsFractionRing S E ∧
      let _ : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
      let slo := markedDeltaLowPoleSection (C₀.marks m₀) D₀.marks
      let hslo := markedDeltaLowPoleSection_comp C₀.base D₀.base (C₀.marks m₀) D₀.marks
        (C₀.markSection m₀) D₀.markSection
      Nonempty (∀ p, NormalizedLowChart (S := S) (clo p) (slo p) (hslo p) n) := by
  classical
  intro algebraTL Xlo clo properLo smoothLo integralLo
  let : Fintype M := Fintype.ofFinite M
  let : Fintype N := Fintype.ofFinite N
  obtain ⟨m₀⟩ := (Nat.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) hThreeC)).1
  let slo := markedDeltaLowPoleSection (C₀.marks m₀) D₀.marks
  let hslo := markedDeltaLowPoleSection_comp C₀.base D₀.base (C₀.marks m₀) D₀.marks
    (C₀.markSection m₀) D₀.markSection
  have hAff (p : MarkedDeltaLowIndex N) : IsAffineOpen (slo p).ker.supportComplement := by
    cases p with
    | inl _ => exact (hPoleC m₀).1
    | inr m => exact (hPoleD m).1
  let : ∀ p : MarkedDeltaLowIndex N,
      Nonempty
        (markedSectionAfterBaseChange (S := E) (clo p) (slo p) (hslo p)).ker.supportComplement := by
    intro p
    cases p with
    | inl _ =>
      let : IsProper C₀.base := C₀.proper
      exact nonempty_markedPole_fibre (E := E) C₀.base C₀.marks C₀.markSection
        C₀.marksDistinct hThreeC m₀
    | inr m =>
      let : IsProper D₀.base := D₀.proper
      exact nonempty_markedPole_fibre (E := E) D₀.base D₀.marks D₀.markSection
        D₀.marksDistinct hThreeD m
  obtain ⟨n, hn, hMin, S, hTS, hS, hFrac, hLow⟩ :=
    exists_common_fg_normalizedMarkedPolePresentations_with_scalarFibres
      E T hT Xlo clo slo hslo hAff (fun p => markedPoleDegreeMinimum (L := L) (clo p))
  refine ⟨m₀, n, hn, hMin, S, hTS, hS, hFrac, ?_⟩
  intro algTS
  have hChart (p : MarkedDeltaLowIndex N) :
      Nonempty (NormalizedLowChart (S := S) (clo p) (slo p) (hslo p) n) := by
    obtain ⟨r, basis, hInv, rels, hGen, hKer, hFibres⟩ := hLow p
    exact ⟨⟨r, hInv, basis, rels, ⟨hGen, hKer⟩, hFibres⟩⟩
  exact ⟨fun p => (hChart p).some⟩

end AnabelianGeometry.WeightFiltration
