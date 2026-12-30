/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceMarkedModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedModelAcrossCoefficientField

/-! # The split marked model at the chosen extended number-field place -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The same literal split generic curve has compatible models over the
enlarged coefficient ring and over the selected original valuation ring. -/
theorem exists_chosenSplitMarkedModel_after_twoCoefficientMaps
    {T S A E F : Type} [CommRing T] [CommRing S] [CommRing A] [Field E] [Field F]
    [Algebra T E] [Algebra E F] [Algebra T F] [IsScalarTower T E F]
    [Algebra S F] [Algebra A F] (ψ : T →+* S) (ρ : S →+* A)
    (hψ : (algebraMap S F).comp ψ = algebraMap T F)
    (hρ : (algebraMap A F).comp ρ = algebraMap S F)
    {C Y X : Scheme} (c : C ⟶ Spec (.of E)) (f : Y ⟶ Spec (.of T))
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : X ⟶ C) [IsOpenImmersion j] (a : C ⟶ Y)
    (ha : IsPullback a c f (Spec.algebraMap T E))
    {I : Type} [Finite I] (m : I → (Spec (.of E) ⟶ C)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hX : (Set.range j)ᶜ = ⋃ i, Set.range (m i))
    (n : I → (Spec (.of T) ⟶ Y)) (hn : ∀ i, n i ≫ f = 𝟙 _)
    (hN : ∀ z : Spec (.of T), Function.Injective (fun i => n i z))
    (hSec : ∀ i, m i ≫ a = Spec.algebraMap T E ≫ n i) :
    let bF := Spec.algebraMap E F
    let cF := pullback.snd c bF
    let XF := pullback bF (j ≫ c)
    let jF := coefficientModelMap bF c j ≫ (pullbackSymmetry bF c).hom
    let pF := pullback.snd bF (j ≫ c)
    let bS := Spec.map (CommRingCat.ofHom ψ)
    let DS := pullback f bS
    let dS := pullback.snd f bS
    let nS (i : I) := baseChangeBoundarySection f bS (n i) (hn i)
    let hnS (i : I) : nS i ≫ dS = 𝟙 _ := baseChangeBoundarySection_snd f bS (n i) (hn i)
    let bA := Spec.map (CommRingCat.ofHom ρ)
    let DA := pullback dS bA
    let dA := pullback.snd dS bA
    let nA (i : I) := baseChangeBoundarySection dS bA (nS i) (hnS i)
    ∃ (aS : pullback c bF ⟶ DS) (IS : DS.IdealSheafData)
      (uS : XF ⟶ (IS.supportComplement : Scheme))
      (aA : pullback c bF ⟶ DA) (IA : DA.IdealSheafData)
      (uA : XF ⟶ (IA.supportComplement : Scheme)),
      IsOpenImmersion jF ∧ IsPullback (jF ≫ cF) pF bF (j ≫ c) ∧
      jF ≫ pullback.fst c bF = pF ≫ j ∧
      IsProper dS ∧ SmoothOfRelativeDimension 1 dS ∧ GeometricallyConnected dS ∧
      IsProper dA ∧ SmoothOfRelativeDimension 1 dA ∧ GeometricallyConnected dA ∧
      aS ≫ pullback.fst f bS = pullback.fst c bF ≫ a ∧
      aA ≫ pullback.fst dS bA = aS ∧
      IsPullback aS cF dS (Spec.algebraMap S F) ∧
      IsPullback aA cF dA (Spec.algebraMap A F) ∧
      IsFiniteEtale (IS.subschemeι ≫ dS) ∧ (IS.support : Set DS) = ⋃ i, Set.range (nS i) ∧
      IsFiniteEtale (IA.subschemeι ≫ dA) ∧ (IA.support : Set DA) = ⋃ i, Set.range (nA i) ∧
      (∀ z : Spec (.of S), Function.Injective (fun i => nS i z)) ∧
      (∀ z : Spec (.of A), Function.Injective (fun i => nA i z)) ∧
      uS ≫ IS.supportComplement.ι = jF ≫ aS ∧
      uA ≫ IA.supportComplement.ι = jF ≫ aA ∧
      IsPullback (jF ≫ cF) uS (Spec.algebraMap S F) (IS.supportComplement.ι ≫ dS) ∧
      IsPullback (jF ≫ cF) uA (Spec.algebraMap A F) (IA.supportComplement.ι ≫ dA) := by
  intro bF cF XF jF pF bS DS dS nS hnS bA DA dA nA
  obtain ⟨hImmF, hOpenF, hBoundF⟩ := literalSplitOpen_baseChange bF c j m hm hX
  let _ : IsOpenImmersion jF := hImmF
  have hjF : jF ≫ pullback.fst c bF = pF ≫ j := by
    change (coefficientModelMap bF c j ≫ (pullbackSymmetry bF c).hom) ≫ pullback.fst c bF = _
    rw [Category.assoc (coefficientModelMap bF c j), pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  have hCoeff : bF ≫ Spec.algebraMap T E = Spec.algebraMap T F := by
    change Spec.map (CommRingCat.ofHom (algebraMap E F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap T E)) = Spec.map (CommRingCat.ofHom (algebraMap T F))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let aF := pullback.fst c bF ≫ a
  have haF : IsPullback aF cF f (Spec.algebraMap T F) :=
    hCoeff ▸ (IsPullback.of_hasPullback c bF).paste_horiz ha
  let mF (i : I) := baseChangeBoundarySection c bF (m i) (hm i)
  have hmF (i : I) : mF i ≫ cF = 𝟙 _ := baseChangeBoundarySection_snd c bF (m i) (hm i)
  have hSecF (i : I) : mF i ≫ aF = Spec.algebraMap T F ≫ n i := by
    calc
      _ = (mF i ≫ pullback.fst c bF) ≫ a :=
        (Category.assoc (mF i) (pullback.fst c bF) a).symm
      _ = (bF ≫ m i) ≫ a :=
        congrArg (fun h : Spec (.of F) ⟶ C => h ≫ a)
          (baseChangeBoundarySection_fst c bF (m i) (hm i))
      _ = bF ≫ m i ≫ a := Category.assoc bF (m i) a
      _ = bF ≫ Spec.algebraMap T E ≫ n i := congrArg (bF ≫ ·) (hSec i)
      _ = _ := by rw [← Category.assoc bF (Spec.algebraMap T E), hCoeff]
  obtain ⟨aS, IS, uS, hPropS, hSmoothS, hGeoS, haS, hCartS, hInjS,
    hMarksS, hEtS, hIS, huS, hOpenS⟩ :=
    exists_originalMarkedOpen_after_chosenCoefficientMap ψ hψ cF f jF aF haF
      mF hmF hBoundF n hn hN hSecF
  let _ : IsProper dS := hPropS
  let _ : SmoothOfRelativeDimension 1 dS := hSmoothS
  let _ : GeometricallyConnected dS := hGeoS
  obtain ⟨aA, IA, uA, hPropA, hSmoothA, hGeoA, haA, hCartA, hInjA, _, hEtA, hIA, huA, hOpenA⟩ :=
    exists_originalMarkedOpen_after_chosenCoefficientMap ρ hρ cF dS jF aS hCartS
      mF hmF hBoundF nS hnS hInjS hMarksS
  exact ⟨aS, IS, uS, aA, IA, uA, hImmF, hOpenF, hjF, hPropS, hSmoothS, hGeoS,
    hPropA, hSmoothA, hGeoA, haS, haA, hCartS, hCartA, hEtS, hIS, hEtA, hIA, hInjS, hInjA,
    huS, huA, hOpenS, hOpenA⟩

end AnabelianGeometry.WeightFiltration
