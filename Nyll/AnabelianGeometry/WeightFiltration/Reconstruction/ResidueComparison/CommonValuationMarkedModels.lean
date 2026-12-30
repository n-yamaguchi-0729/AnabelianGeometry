/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.ActualPoleCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenSplitNumberFieldModel
public import Mathlib.FieldTheory.Galois.GaloisClosure

/-! # Marked models at the common original valuation -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms
open NumberField IsDedekindDomain
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

section OneCurve

variable {k E F T S A : Type} [Field k] [Field E] [Field F]
  [CommRing T] [CommRing S] [CommRing A]
  [Algebra k E] [Algebra E F] [Algebra k F] [Algebra T E] [Algebra S F] [Algebra A F]
  (ψ : T →+* S) (ρ : S →+* A)
  {C X : Scheme} (c : C ⟶ Spec (.of k)) (j : X ⟶ C)

variable {I : Type} (m : I → (Spec (.of E) ⟶ pullback c (Spec.algebraMap k E)))
  (M : MarkedOpenModel T (pullback.snd c (Spec.algebraMap k E))
    (coefficientModelMap (Spec.algebraMap k E) c j ≫
      (pullbackSymmetry (Spec.algebraMap k E) c).hom) m)

/-- At the selected valuation ring, the chosen model and the enlarged coefficient model
have the same literal generic open over the original curve and retain the original sections. -/
@[expose] def ChosenPlaceMarkedModel : Prop :=
  let bE := Spec.algebraMap k E
  let bF := Spec.algebraMap E F
  let cE := pullback.snd c bE
  let jE := coefficientModelMap bE c j ≫ (pullbackSymmetry bE c).hom
  let CF := pullback cE bF
  let cF := pullback.snd cE bF
  let XF := pullback bF (jE ≫ cE)
  let pCF := pullback.fst cE bF ≫ pullback.fst c bE
  let pXF := pullback.snd bF (jE ≫ cE) ≫ pullback.snd bE (j ≫ c)
  let jF := coefficientModelMap bF cE jE ≫ (pullbackSymmetry bF cE).hom
  let gXF := jF ≫ cF
  let bS := Spec.map (CommRingCat.ofHom ψ)
  let DS := pullback M.base bS
  let dS := pullback.snd M.base bS
  let nS (l : I) := baseChangeBoundarySection M.base bS (M.marks l) (M.markSection l)
  let hnS (l : I) : nS l ≫ dS = 𝟙 _ :=
    baseChangeBoundarySection_snd M.base bS (M.marks l) (M.markSection l)
  let bA := Spec.map (CommRingCat.ofHom ρ)
  let DA := pullback dS bA
  let dA := pullback.snd dS bA
  let nA (l : I) := baseChangeBoundarySection dS bA (nS l) (hnS l)
  ∃ (aS : CF ⟶ DS) (IS : DS.IdealSheafData) (uS : XF ⟶ (IS.supportComplement : Scheme))
    (aA : CF ⟶ DA) (IA : DA.IdealSheafData) (uA : XF ⟶ (IA.supportComplement : Scheme)),
    IsOpenImmersion jF ∧
    IsPullback cF pCF (Spec.algebraMap k F) c ∧
    IsPullback gXF pXF (Spec.algebraMap k F) (j ≫ c) ∧
    jF ≫ pCF = pXF ≫ j ∧
    IsProper dS ∧ SmoothOfRelativeDimension 1 dS ∧ GeometricallyConnected dS ∧
    IsProper dA ∧ SmoothOfRelativeDimension 1 dA ∧ GeometricallyConnected dA ∧
    aS ≫ pullback.fst M.base bS = pullback.fst cE bF ≫ M.comparison ∧
    aA ≫ pullback.fst dS bA = aS ∧
    IsPullback aS cF dS (Spec.algebraMap S F) ∧
    IsPullback aA cF dA (Spec.algebraMap A F) ∧
    IsFiniteEtale (IS.subschemeι ≫ dS) ∧ (IS.support : Set DS) = ⋃ l, Set.range (nS l) ∧
    IsFiniteEtale (IA.subschemeι ≫ dA) ∧ (IA.support : Set DA) = ⋃ l, Set.range (nA l) ∧
    (∀ l, nS l ≫ dS = 𝟙 _) ∧ (∀ l, nA l ≫ dA = 𝟙 _) ∧
    (∀ z : Spec (.of S), Function.Injective (fun l => nS l z)) ∧
    (∀ z : Spec (.of A), Function.Injective (fun l => nA l z)) ∧
    uS ≫ IS.supportComplement.ι = jF ≫ aS ∧
    uA ≫ IA.supportComplement.ι = jF ≫ aA ∧
    IsPullback gXF uS (Spec.algebraMap S F) (IS.supportComplement.ι ≫ dS) ∧
    IsPullback gXF uA (Spec.algebraMap A F) (IA.supportComplement.ι ≫ dA)

variable [IsScalarTower k E F]

/-- The literal base change of the split model over `E` gives the two integral models at
the prescribed coefficient maps and the Cartesian generic open over the original field. -/
theorem chosenPlaceMarkedModel_of_actualCoefficientMaps [Finite I] [IsOpenImmersion j]
    (hψ : (algebraMap S F).comp ψ = (algebraMap E F).comp (algebraMap T E))
    (hρ : (algebraMap A F).comp ρ = algebraMap S F)
    (hm : ∀ l, m l ≫ pullback.snd c (Spec.algebraMap k E) = 𝟙 _)
    (hBoundary : (Set.range (coefficientModelMap (Spec.algebraMap k E) c j ≫
      (pullbackSymmetry (Spec.algebraMap k E) c).hom))ᶜ = ⋃ l, Set.range (m l)) :
    ChosenPlaceMarkedModel (F := F) ψ ρ c j m M := by
  let bE := Spec.algebraMap k E
  let bF := Spec.algebraMap E F
  let cE := pullback.snd c bE
  let jE := coefficientModelMap bE c j ≫ (pullbackSymmetry bE c).hom
  let _ : Algebra T F := ((algebraMap E F).comp (algebraMap T E)).toAlgebra
  let _ : IsScalarTower T E F := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsProper M.base := M.proper
  let _ : SmoothOfRelativeDimension 1 M.base := M.smooth
  let _ : GeometricallyConnected M.base := M.connected
  let _ : IsOpenImmersion (coefficientModelMap bE c j) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback bE c j).flip inferInstance
  let _ : IsOpenImmersion jE := IsOpenImmersion.comp
    (f := coefficientModelMap bE c j) (g := (pullbackSymmetry bE c).hom)
  have hCoeff : bF ≫ bE = Spec.algebraMap k F := by
    change Spec.map (CommRingCat.ofHom (algebraMap E F)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k E)) =
      Spec.map (CommRingCat.ofHom (algebraMap k F))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hPropF : IsPullback (pullback.snd cE bF) (pullback.fst cE bF ≫ pullback.fst c bE)
      (Spec.algebraMap k F) c :=
    hCoeff ▸ (IsPullback.of_hasPullback cE bF).flip.paste_vert (IsPullback.of_hasPullback c bE).flip
  have hEStructure : jE ≫ cE = pullback.fst bE (j ≫ c) := by
    change (coefficientModelMap bE c j ≫ (pullbackSymmetry bE c).hom) ≫ pullback.snd c bE = _
    rw [Category.assoc (coefficientModelMap bE c j), pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hECart : IsPullback (jE ≫ cE) (pullback.snd bE (j ≫ c)) bE (j ≫ c) :=
    hEStructure.symm ▸ IsPullback.of_hasPullback bE (j ≫ c)
  have hEInclusion : jE ≫ pullback.fst c bE = pullback.snd bE (j ≫ c) ≫ j := by
    change (coefficientModelMap bE c j ≫ (pullbackSymmetry bE c).hom) ≫ pullback.fst c bE = _
    rw [Category.assoc (coefficientModelMap bE c j), pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  obtain ⟨aS, IS, uS, aA, IA, uA, hImm, hEFOpen, hEFInclusion, hPropS, hDimS, hGeoS,
    hPropA, hDimA, hGeoA, haS, haA, hCartS, hCartA, hEtS, hSupportS, hEtA, hSupportA,
    hDistinctS, hDistinctA, hOpenS, hOpenA, hUCartS, hUCartA⟩ :=
    exists_chosenSplitMarkedModel_after_twoCoefficientMaps ψ ρ hψ hρ cE M.base jE
      M.comparison M.properSquare m hm hBoundary
      M.marks M.markSection M.marksDistinct M.marksCompare
  unfold ChosenPlaceMarkedModel
  refine ⟨aS, IS, uS, aA, IA, uA, hImm, hPropF, hCoeff ▸ hEFOpen.paste_vert hECart,
    ?_, hPropS, hDimS, hGeoS, hPropA, hDimA, hGeoA, haS, haA, hCartS, hCartA,
    hEtS, hSupportS, hEtA, hSupportA, ?_, ?_, hDistinctS, hDistinctA,
    hOpenS, hOpenA, hUCartS, hUCartA⟩
  · let jF := coefficientModelMap bF cE jE ≫ (pullbackSymmetry bF cE).hom
    let p := pullback.fst cE bF
    let u := pullback.snd bF (jE ≫ cE)
    let e := pullback.fst c bE
    let v := pullback.snd bE (j ≫ c)
    change jF ≫ (p ≫ e) = (u ≫ v) ≫ j
    calc
      _ = (jF ≫ p) ≫ e := (Category.assoc jF p e).symm
      _ = (u ≫ jE) ≫ e :=
        congrArg (fun l : pullback bF (jE ≫ cE) ⟶ pullback c bE => l ≫ e) hEFInclusion
      _ = u ≫ (jE ≫ e) := Category.assoc u jE e
      _ = u ≫ (v ≫ j) := congrArg (u ≫ ·) hEInclusion
      _ = _ := (Category.assoc u v j).symm
  · intro l
    exact baseChangeBoundarySection_snd _ _ (M.marks l) (M.markSection l)
  · intro l
    exact baseChangeBoundarySection_snd _ _ _ _

end OneCurve

/-- At one chosen valuation ring, both marked models over the same enlarged coefficient
ring have their literal generic open projections and the same split boundary labels. -/
theorem chosenPlaceMarkedModels_of_commonCoefficientEnlargement
    {k E F A : Type} [Field k] [Field E] [Field F] [CommRing A]
    [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F] [Algebra A F]
    {T S : Subalgebra ℤ E} (hTS : T ≤ S) (ρ : S →+* A)
    (hρ : (algebraMap A F).comp ρ = (algebraMap E F).comp S.val.toRingHom)
    {C D X Y : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    {I J : Type} [Finite I] [Finite J]
    (m : I → (Spec (.of E) ⟶ pullback c (Spec.algebraMap k E)))
    (n : J → (Spec (.of E) ⟶ pullback d (Spec.algebraMap k E)))
    (hm : ∀ l, m l ≫ pullback.snd c (Spec.algebraMap k E) = 𝟙 _)
    (hn : ∀ l, n l ≫ pullback.snd d (Spec.algebraMap k E) = 𝟙 _)
    (hM : (Set.range (coefficientModelMap (Spec.algebraMap k E) c j ≫
      (pullbackSymmetry (Spec.algebraMap k E) c).hom))ᶜ = ⋃ l, Set.range (m l))
    (hN : (Set.range (coefficientModelMap (Spec.algebraMap k E) d i ≫
      (pullbackSymmetry (Spec.algebraMap k E) d).hom))ᶜ = ⋃ l, Set.range (n l))
    (M : MarkedOpenModel T (pullback.snd c (Spec.algebraMap k E))
      (coefficientModelMap (Spec.algebraMap k E) c j ≫
        (pullbackSymmetry (Spec.algebraMap k E) c).hom) m)
    (N : MarkedOpenModel T (pullback.snd d (Spec.algebraMap k E))
      (coefficientModelMap (Spec.algebraMap k E) d i ≫
        (pullbackSymmetry (Spec.algebraMap k E) d).hom) n) :
    let _ : Algebra S F := ((algebraMap E F).comp S.val.toRingHom).toAlgebra
    let ψ := (Subalgebra.inclusion hTS).toRingHom
    ChosenPlaceMarkedModel (F := F) ψ ρ c j m M ∧
      ChosenPlaceMarkedModel (F := F) ψ ρ d i n N := by
  intro hSF ψ
  let _ : Algebra S F := hSF
  have hψ : (algebraMap S F).comp ψ = (algebraMap E F).comp (algebraMap T E) := rfl
  have hρ' : (algebraMap A F).comp ρ = algebraMap S F := hρ
  exact ⟨chosenPlaceMarkedModel_of_actualCoefficientMaps ψ ρ c j m M
      hψ hρ' hm hM,
    chosenPlaceMarkedModel_of_actualCoefficientMaps ψ ρ d i n N
      hψ hρ' hn hN⟩

/-- Specialize both chosen models using the actual coefficient map at the place of the
finite Galois enlargement. The field here is the one used in the selected-place theorem. -/
theorem chosenPlaceMarkedModels_at_originalValuation
    {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (E F : FiniteGaloisIntermediateField k K) (hEF : E ≤ F)
    {T S : Subalgebra ℤ E} (hTS : T ≤ S)
    {C D X Y : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    {I J : Type} [Finite I] [Finite J]
    (m : I → (Spec (.of E) ⟶ pullback c (Spec.algebraMap k E)))
    (n : J → (Spec (.of E) ⟶ pullback d (Spec.algebraMap k E)))
    (hm : ∀ l, m l ≫ pullback.snd c (Spec.algebraMap k E) = 𝟙 _)
    (hn : ∀ l, n l ≫ pullback.snd d (Spec.algebraMap k E) = 𝟙 _)
    (hM : (Set.range (coefficientModelMap (Spec.algebraMap k E) c j ≫
      (pullbackSymmetry (Spec.algebraMap k E) c).hom))ᶜ = ⋃ l, Set.range (m l))
    (hN : (Set.range (coefficientModelMap (Spec.algebraMap k E) d i ≫
      (pullbackSymmetry (Spec.algebraMap k E) d).hom))ᶜ = ⋃ l, Set.range (n l))
    (M : MarkedOpenModel T (pullback.snd c (Spec.algebraMap k E))
      (coefficientModelMap (Spec.algebraMap k E) c j ≫
        (pullbackSymmetry (Spec.algebraMap k E) c).hom) m)
    (N : MarkedOpenModel T (pullback.snd d (Spec.algebraMap k E))
      (coefficientModelMap (Spec.algebraMap k E) d i ≫
        (pullbackSymmetry (Spec.algebraMap k E) d).hom) n) :
    let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
    let _ : Module.Finite k L := F.finiteDimensional
    let _ : NumberField L := NumberField.of_module_finite k L
    ∀ v : HeightOneSpectrum (𝓞 L),
      let A := (v.valuation L).valuationSubring
      ∀ ρ : S →+* A,
        A.subtype.comp ρ = (algebraMap E L).comp S.val.toRingHom →
        let _ : Algebra S L := ((algebraMap E L).comp S.val.toRingHom).toAlgebra
        let ψ := (Subalgebra.inclusion hTS).toRingHom
        ChosenPlaceMarkedModel (F := L) ψ ρ c j m M ∧
          ChosenPlaceMarkedModel (F := L) ψ ρ d i n N := by
  intro L hFinite hNF v A ρ hρ hSL ψ
  exact chosenPlaceMarkedModels_of_commonCoefficientEnlargement (F := L) hTS ρ hρ
    c d j i m n hm hn hM hN M N

end AnabelianGeometry.WeightFiltration
