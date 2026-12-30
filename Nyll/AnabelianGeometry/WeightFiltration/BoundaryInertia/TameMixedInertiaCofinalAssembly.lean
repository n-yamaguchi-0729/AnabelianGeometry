module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaFixedCounts
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetAbelianCoverSections

/-! # Recovering inertia from the matched open arithmetic sections -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC

attribute [local instance] FiniteBoundaryPlaceChart.baseField FiniteBoundaryPlaceChart.lowerField
  FiniteBoundaryPlaceChart.upperField FiniteBoundaryPlaceChart.baseLower
  FiniteBoundaryPlaceChart.baseUpper FiniteBoundaryPlaceChart.fieldExtension
  FiniteBoundaryPlaceChart.scalarTower FiniteBoundaryPlaceChart.finiteExtension
  FiniteBoundaryPlaceChart.galoisExtension

namespace ProCGroups.ProC.FiniteBoundaryPlaceChart

/-- Relabel the deck group without changing the literal geometric chart. -/
def relabelDeck {D D' : Type*} [Group D] [Group D'] (Y : FiniteBoundaryPlaceChart D')
    (e : D ≃* D') : FiniteBoundaryPlaceChart D where
  k := Y.k
  F := Y.F
  L := Y.L
  baseField := Y.baseField
  lowerField := Y.lowerField
  upperField := Y.upperField
  baseLower := Y.baseLower
  baseUpper := Y.baseUpper
  fieldExtension := Y.fieldExtension
  scalarTower := Y.scalarTower
  finiteExtension := Y.finiteExtension
  galoisExtension := Y.galoisExtension
  boundary := Y.boundary
  deck := e.trans Y.deck
  finiteBoundary := Y.finiteBoundary
  cyclicStabilizer := Y.cyclicStabilizer

/-- Relabeling the finite deck projection retains the images of the literal
boundary family in the field Galois group. -/
theorem relabelDeck_inertiaRange
    {A A' D D' : Type*} [Group A] [Group A'] [Group D] [Group D']
    {T : Type} (J : T → Subgroup A') (f : A' →* A) (q : A →* D) (q' : A' →* D')
    (δ : D ≃* D') (Y : FiniteBoundaryPlaceChart D') (hδ : ∀ b, δ (q (f b)) = q' b) :
    Set.range (fun t => (((J t).map f).map q).map (Y.relabelDeck δ).deck.toMonoidHom) =
      Set.range (fun t => ((J t).map q').map Y.deck.toMonoidHom) := by
  apply congrArg Set.range
  funext t
  apply Subgroup.ext
  intro b
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨q' x, ⟨x, hx, rfl⟩, congrArg Y.deck (hδ x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨q (f x), ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, congrArg Y.deck (hδ x)⟩

end ProCGroups.ProC.FiniteBoundaryPlaceChart

namespace ProCGroups.ProC

/-- Cofinal chart counts comparing the source family with the transported
target family in the source group. -/
def CofinalMappedBoundaryCharts
    {A A' : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group A']
    {S T : Type} (f : A' →* A) (I : S → Subgroup A) (J : T → Subgroup A') : Prop :=
  ∀ U : OpenNormalSubgroup A, ∃ V : OpenNormalSubgroup A, V ≤ U ∧
    let D := A ⧸ (V : Subgroup A)
    let q := QuotientGroup.mk' (V : Subgroup A)
    ∃ X Y : FiniteBoundaryPlaceChart D,
      Set.range (fun s => ((I s).map q).map X.deck.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(X.L/X.F) : X.UpperBoundary → _) ∧
      Set.range (fun t => (((J t).map f).map q).map Y.deck.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(Y.L/Y.F) : Y.UpperBoundary → _) ∧
      ∀ H : Subgroup D, Nat.card (X.IntermediateBoundary H) = Nat.card (Y.IntermediateBoundary H)

/-- Transporting one closed family through a geometric equivalence retains
the literal Galois action and the unique matching. -/
theorem existsUnique_equivariantBoundaryEquiv_of_mapped_cofinalCharts
    {A A' : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [TotallyDisconnectedSpace A]
    [Group A'] [TopologicalSpace A']
    {Γ : Type*} [Group Γ] {S T : Type} [Finite S] [Finite T]
    [MulAction Γ S] [MulAction Γ T] (E : A ≃ₜ* A')
    (ρ : Γ →* MulAut A) (ρ' : Γ →* MulAut A') (hρ : ∀ γ a, E (ρ γ a) = ρ' γ (E a))
    (I : S → ClosedSubgroup A) (J : T → ClosedSubgroup A')
    (hI : Function.Injective (fun s => (I s : Subgroup A)))
    (hJ : Function.Injective (fun t => (J t : Subgroup A')))
    (hρI : ∀ γ s, (I s : Subgroup A).map (ρ γ).toMonoidHom = (I (γ • s) : Subgroup A))
    (hρJ : ∀ γ t, (J t : Subgroup A').map (ρ' γ).toMonoidHom = (J (γ • t) : Subgroup A'))
    (hcharts : CofinalMappedBoundaryCharts E.symm.toMonoidHom
      (fun s => (I s : Subgroup A)) (fun t => (J t : Subgroup A'))) :
    ∃! τ : S ≃ T,
      (∀ s, (I s : Subgroup A).map E.toMonoidHom = (J (τ s) : Subgroup A')) ∧
        (∀ (γ : Γ) (s : S), τ (γ • s) = γ • τ s) := by
  let K (t : T) : ClosedSubgroup A :=
    ⟨(J t : Subgroup A').map E.symm.toMonoidHom, by
      rw [Subgroup.map_equiv_eq_comap_symm' E.symm.toMulEquiv]
      exact (J t).isClosed'.preimage E.continuous⟩
  have hK : Function.Injective (fun t => (K t : Subgroup A)) := by
    intro s t h
    exact hJ (Subgroup.map_injective E.symm.injective h)
  have hρK (γ : Γ) (t : T) :
      (K t : Subgroup A).map (ρ γ).toMonoidHom = (K (γ • t) : Subgroup A) := by
    have hc : (ρ γ).toMonoidHom.comp E.symm.toMonoidHom =
        E.symm.toMonoidHom.comp (ρ' γ).toMonoidHom := by
      apply MonoidHom.ext
      intro b
      change ρ γ (E.symm b) = E.symm (ρ' γ b)
      apply E.injective
      exact (hρ γ (E.symm b)).trans ((congrArg (ρ' γ) (E.apply_symm_apply b)).trans
        (E.apply_symm_apply _).symm)
    change ((J t : Subgroup A').map E.symm.toMonoidHom).map (ρ γ).toMonoidHom =
      (J (γ • t) : Subgroup A').map E.symm.toMonoidHom
    rw [Subgroup.map_map, hc, ← Subgroup.map_map, hρJ]
  obtain ⟨τ, hτ, hunique⟩ := existsUnique_equivariantBoundaryEquiv_of_cofinal_placeCharts
    ρ I K hI hK hρI hρK hcharts
  have hcorrect (s : S) (t : T) : (I s : Subgroup A) = (K t : Subgroup A) ↔
      (I s : Subgroup A).map E.toMonoidHom = (J t : Subgroup A') :=
    eq_comm.trans (Subgroup.map_symm_eq_iff_map_eq (I s : Subgroup A) (e := E.toMulEquiv))
  refine ⟨τ, ⟨fun s => (hcorrect s (τ s)).mp (hτ.1 s), hτ.2⟩, ?_⟩
  intro τ' hτ'
  exact hunique τ' ⟨fun s => (hcorrect s (τ' s)).mpr (hτ'.1 s), hτ'.2⟩

end ProCGroups.ProC

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

variable (sigma sigma' : Set ℕ)
  {P P' : Type u} [Group P] [Group P'] [TopologicalSpace P] [TopologicalSpace P']
  [IsTopologicalGroup P] [IsTopologicalGroup P'] [T2Space P] [T2Space P']
  [CompactSpace P] [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)

local notation "B" => ArithmeticAbelianQuotient sigma sigma' π
local notation "p" => arithmeticAbelianProjection sigma sigma' π
local notation "p'" => arithmeticAbelianProjection sigma sigma' π'
local notation "A" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom p)
local notation "A'" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom p')
local notation "eA" => abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he
local notation "section'" => abelianFirstCoverSectionOfMarked sigma sigma' π π' e he

/-- Two finite boundary charts compare the original inertia images and the
intermediate boundary counts with the specified deck relabeling. -/
def FiniteBoundaryChartPairMatches
    {D₁ D₂ G₁ G₂ : Type*} [Group D₁] [Group D₂] [Group G₁] [Group G₂]
    {S T : Type} (I : S → Subgroup G₁) (J : T → Subgroup G₂)
    (q : G₁ →* D₁) (q' : G₂ →* D₂) (δ : D₁ ≃* D₂) : Prop :=
  ∃ X : FiniteBoundaryPlaceChart D₁, ∃ Y : FiniteBoundaryPlaceChart D₂,
    Set.range (fun s => ((I s).map q).map X.deck.toMonoidHom) =
      Set.range (MulAction.stabilizer Gal(X.L/X.F) : X.UpperBoundary → _) ∧
    Set.range (fun t => ((J t).map q').map Y.deck.toMonoidHom) =
      Set.range (MulAction.stabilizer Gal(Y.L/Y.F) : Y.UpperBoundary → _) ∧
    ∀ H : Subgroup D₁, Nat.card (X.IntermediateBoundary H) =
      Nat.card ((Y.relabelDeck δ).IntermediateBoundary H)

/-- The original inertia images and intermediate boundary counts on a fixed section. -/
def MatchedOpenBoundaryChartsAt {S T : Type} (I : S → Subgroup A) (J : T → Subgroup A')
    (U : OpenNormalSubgroup B) : Prop :=
  let V := section' U
  let δ := abelianFirstOpenDeckEquivOfMarked sigma sigma' π π' e he U
  let q := QuotientGroup.mk' (geometricCoverOpenNormal p U : Subgroup A)
  let q' := QuotientGroup.mk' (geometricCoverOpenNormal p' V : Subgroup A')
  FiniteBoundaryChartPairMatches I J q q' δ.toMulEquiv

/-- Every actual open arithmetic section has the matched finite deck charts. -/
def MatchedOpenBoundaryCharts {S T : Type} (I : S → Subgroup A) (J : T → Subgroup A') : Prop :=
  ∀ U, MatchedOpenBoundaryChartsAt sigma sigma' π π' e he I J U

omit [CompactSpace P] [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P'] [T2Space Γ] in
private theorem mappedBoundaryCharts_on_openSection
    {S T : Type} (I : S → Subgroup A) (J : T → Subgroup A')
    (hcharts : MatchedOpenBoundaryCharts sigma sigma' π π' e he I J)
    (U : OpenNormalSubgroup B) :
    let V := geometricCoverOpenNormal p U
    let q := QuotientGroup.mk' (V : Subgroup A)
    ∃ X Y : FiniteBoundaryPlaceChart (A ⧸ (V : Subgroup A)),
      Set.range (fun s => ((I s).map q).map X.deck.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(X.L/X.F) : X.UpperBoundary → _) ∧
      Set.range (fun t => (((J t).map (eA).symm.toMonoidHom).map q).map Y.deck.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(Y.L/Y.F) : Y.UpperBoundary → _) ∧
      ∀ H : Subgroup (A ⧸ (V : Subgroup A)),
        Nat.card (X.IntermediateBoundary H) = Nat.card (Y.IntermediateBoundary H) := by
  intro V q
  let V' := geometricCoverOpenNormal p' (section' U)
  let q' := QuotientGroup.mk' (V' : Subgroup A')
  let E : A ≃ₜ* A' := eA
  let δ : (A ⧸ (V : Subgroup A)) ≃ₜ* (A' ⧸ (V' : Subgroup A')) :=
    abelianFirstOpenDeckEquivOfMarked sigma sigma' π π' e he U
  have hAt : MatchedOpenBoundaryChartsAt sigma sigma' π π' e he I J U := hcharts U
  unfold MatchedOpenBoundaryChartsAt at hAt
  obtain ⟨X, Y, hX, hY, hcounts⟩ := hAt
  let Y₀ := Y.relabelDeck δ.toMulEquiv
  have hδ (b : A') : δ (q (E.symm b)) = q' b := by
    have hMap : Subgroup.map E.toMonoidHom (V : Subgroup A) = (V' : Subgroup A') :=
      abelianFirstCoverSectionOfMarked_geometric sigma sigma' π π' e he U
    have hq : δ (q (E.symm b)) = q' (E (E.symm b)) :=
      QuotientGroup.congrₜ_apply_mk (V : Subgroup A) (V' : Subgroup A') E hMap (E.symm b)
    exact hq.trans (congrArg q' (E.apply_symm_apply b))
  have hRelabel := FiniteBoundaryPlaceChart.relabelDeck_inertiaRange J E.symm.toMonoidHom
    q q' δ.toMulEquiv Y hδ
  exact ⟨X, Y₀, hX, hRelabel.trans hY, hcounts⟩

omit [TotallyDisconnectedSpace P'] in
/-- Actual open arithmetic sections meet the geometric kernel cofinally,
and the marked deck comparison computes the same projected target inertia. -/
theorem cofinalMappedBoundaryCharts_of_matchedOpenSections
    {S T : Type} (I : S → Subgroup A) (J : T → Subgroup A')
    (hcharts : MatchedOpenBoundaryCharts sigma sigma' π π' e he I J) :
    CofinalMappedBoundaryCharts (eA).symm.toMonoidHom I J := by
  intro W
  have hcofinal : ∃ U : OpenNormalSubgroup B,
      (geometricCoverOpenNormal p U : Subgroup A) ≤ (W : Subgroup A) :=
    exists_cofinal_abelianFirstCoverSection sigma sigma' π W.toOpenSubgroup
  obtain ⟨U, hU⟩ := hcofinal
  exact ⟨geometricCoverOpenNormal p U, hU,
    mappedBoundaryCharts_on_openSection sigma sigma' π π' e he I J hcharts U⟩

omit [TotallyDisconnectedSpace P'] in
/-- The actual matched open arithmetic sections determine the unique
Galois-equivariant inertia correspondence in the first geometric kernels. -/
theorem existsUnique_equivariantBoundaryEquiv_of_matchedOpenSections
    {S T : Type} [Finite S] [Finite T] [MulAction Γ S] [MulAction Γ T]
    (ρ : Γ →* MulAut A) (ρ' : Γ →* MulAut A') (hρ : ∀ γ a, eA (ρ γ a) = ρ' γ (eA a))
    (I : S → ClosedSubgroup A) (J : T → ClosedSubgroup A')
    (hI : Function.Injective (fun s => (I s : Subgroup A)))
    (hJ : Function.Injective (fun t => (J t : Subgroup A')))
    (hρI : ∀ γ s, (I s : Subgroup A).map (ρ γ).toMonoidHom = (I (γ • s) : Subgroup A))
    (hρJ : ∀ γ t, (J t : Subgroup A').map (ρ' γ).toMonoidHom = (J (γ • t) : Subgroup A'))
    (hcharts : MatchedOpenBoundaryCharts sigma sigma' π π' e he
      (fun s => (I s : Subgroup A)) (fun t => (J t : Subgroup A'))) :
    ∃! τ : S ≃ T,
      (∀ s, (I s : Subgroup A).map (eA).toMonoidHom = (J (τ s) : Subgroup A')) ∧
        (∀ (γ : Γ) (s : S), τ (γ • s) = γ • τ s) := by
  let a := arithmeticAbelianGeometricEquiv sigma sigma' π
  let : CompactSpace A := a.toHomeomorph.compactSpace
  let : TotallyDisconnectedSpace A := a.toHomeomorph.totallyDisconnectedSpace
  exact existsUnique_equivariantBoundaryEquiv_of_mapped_cofinalCharts
    eA ρ ρ' hρ I J hI hJ hρI hρJ
    (cofinalMappedBoundaryCharts_of_matchedOpenSections sigma sigma' π π' e he _ _ hcharts)

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
