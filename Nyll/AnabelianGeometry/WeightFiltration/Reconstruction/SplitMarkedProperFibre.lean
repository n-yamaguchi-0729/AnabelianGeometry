/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryBaseChange
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.Ramification.MarkedOpenBoundaryPlaces
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType
public import Nyll.SchemeTheory.Divisors.LocalComplement

/-! # The actual proper and open fibres of a split marked model -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open Scheme.IdealSheafData

namespace AnabelianGeometry.WeightFiltration

/-- The open fibre of a split marked family is the marked open of the same
proper fibre. Its inclusion and projection are the actual pullback maps. -/
theorem exists_splitMarkedProperFibre
    {B X : Scheme} (c : X ⟶ B) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c] (I : X.IdealSheafData)
    [IsFiniteEtale (I.subschemeι ≫ c)]
    {ι : Type} (m : ι → (B ⟶ X)) (hm : ∀ i, m i ≫ c = 𝟙 B)
    (hI : (I.support : Set X) = ⋃ i, Set.range (m i))
    {k : Type} [Field k] (s : Spec (.of k) ⟶ B) :
    let O := I.supportComplement
    let Z := pullback s (O.ι ≫ c)
    let Y := pullback c s
    let d := pullback.snd c s
    let a := pullback.fst c s
    let J := I.comap a
    let b := pullback.snd s (O.ι ≫ c)
    ∃ (_ : IsIntegral Y) (_ : IsIntegral Z) (_ : IsNormalIntegral Y) (_ : IsNormalIntegral Z)
      (_ : IsLocallyNoetherian Z) (j : Z ⟶ Y),
      IsOpenImmersion j ∧ QuasiCompact j ∧ QuasiSeparated j ∧
      j ≫ a = b ≫ O.ι ∧ j ≫ d = pullback.fst s (O.ι ≫ c) ∧
      Set.range j = (J.support : Set Y)ᶜ := by
  intro O Z Y d a J b
  have hO : (O : Set X) = (I.support : Set X)ᶜ := rfl
  let _ : Nonempty Z := nonempty_relativeOpenFibre_of_splitBoundary c I m hm hI O hO s
  let _ : GeometricallyConnected d := inferInstanceAs (GeometricallyConnected (pullback.snd c s))
  let hd : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c s) inferInstance
  let _ : Smooth d := hd.smooth
  let _ : GeometricallyIntegral d := Smooth.geometricallyIntegral_of_geometricallyConnected d
  let _ : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton d
  let _ : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral d
  let _ : IsProper d := inferInstanceAs (IsProper (pullback.snd c s))
  let _ : IsNoetherian Y := LocallyOfFiniteType.isNoetherian d
  let l := coefficientModelMap s c O.ι
  let e := pullbackSymmetry s c
  let j := l ≫ e.hom
  have h₁ : j ≫ a = b ≫ O.ι := by
    change (l ≫ e.hom) ≫ pullback.fst c s = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  have h₂ : j ≫ d = pullback.fst s (O.ι ≫ c) := by
    change (l ≫ e.hom) ≫ pullback.snd c s = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hp := relativeFibreOpen_isPullback_of_projections c O.ι s j h₁ h₂
  let _ : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp.flip
    (inferInstance : IsOpenImmersion O.ι)
  let _ : IsIntegral Z := isIntegral_of_isOpenImmersion j
  let _ : Smooth (j ≫ d) := inferInstance
  let _ : IsNormalIntegral Z := Smooth.isNormalIntegral_of_isIntegral (j ≫ d)
  let _ : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (j ≫ d)
  let _ : TopologicalSpace.NoetherianSpace Z :=
    j.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : QuasiCompact j := inferInstance
  let _ : QuasiSeparated j := inferInstance
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j,
    inferInstance, inferInstance, inferInstance, h₁, h₂, ?_⟩
  have hR := relativeFibreOpen_range_of_projections c O.ι s j h₁ h₂
  rw [hR, Scheme.Opens.range_ι]
  change (a ⁻¹ᵁ I.supportComplement : Set Y) = (J.support : Set Y)ᶜ
  rw [← I.supportComplement_comap a]
  rfl

/-- Rational disjoint sections label exactly the omitted places of the
original open, so the number of punctures survives passage to a fibre. -/
theorem natCard_openBoundaryPlaces_of_splitSections
    {k F : Type} [Field k] [Field F] [Algebra k F]
    (M : CurveModel k F) {U : Scheme} (j : U ⟶ M.C) [IsOpenImmersion j]
    {ι : Type} (m : ι → (Spec (.of k) ⟶ M.C))
    (hm : ∀ i, m i ≫ M.toBase = 𝟙 _)
    (hinj : Function.Injective (fun i => m i (IsLocalRing.closedPoint k)))
    (hJ : (Set.range j)ᶜ = ⋃ i, Set.range (m i)) :
    Nat.card (M.openBoundaryPlaces j) = Nat.card ι := by
  let _ : IsProper M.toBase := M.isProper
  let z := IsLocalRing.closedPoint k
  have hclosed (i : ι) : IsClosed ({m i z} : Set M.C) := by
    let _ : IsClosedImmersion (m i ≫ M.toBase) := by rw [hm i]; infer_instance
    let _ : IsClosedImmersion (m i) := IsClosedImmersion.of_comp (m i) M.toBase
    have hr : Set.range (m i) = {m i z} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (Set.mem_singleton_iff).2 (congrArg (m i) (Subsingleton.elim y z))
      · intro hx
        rw [Set.mem_singleton_iff.mp hx]
        exact Set.mem_range_self z
    rw [← hr]
    exact (m i).isClosedEmbedding.isClosed_range
  let p (i : ι) : closedPoints M.C := ⟨m i z, mem_closedPoints_iff.mpr (hclosed i)⟩
  have hRange : Set.range (fun i => (p i).val) = (Set.range j)ᶜ := by
    rw [hJ]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_range_self z⟩
    · intro hx
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, congrArg (m i) (Subsingleton.elim z y)⟩
  obtain ⟨e, _⟩ := M.exists_openBoundaryPlaces_equiv_of_closedPointFamily j p hinj hRange
  exact Nat.card_congr e.symm

end AnabelianGeometry.WeightFiltration

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve EtaleFundamentalGroups AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.FiniteField

/-- The disjoint rational markings also label the geometric boundary used
by the tame reconstruction theorem. -/
theorem natCard_geometricBoundaryPoint_of_splitSections
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    {C X : Scheme} (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    [IsProper c] [SmoothOfRelativeDimension 1 c] (i : X ⟶ C) [IsOpenImmersion i]
    {T : Type} (m : T → (Spec (.of k) ⟶ C)) (hm : ∀ j, m j ≫ c = 𝟙 _)
    (hDisj : ∀ j l, j ≠ l → Disjoint (Set.range (m j)) (Set.range (m l)))
    (hMarks : (Set.range i)ᶜ = ⋃ j, Set.range (m j)) :
    Nat.card (GeometricBoundaryPoint k κ c i) = Nat.card T := by
  let b := Spec.algebraMap k κ
  let Y := pullback b c
  let d := pullback.fst b c
  let q := pullback.snd b c
  let j := coefficientModelMap b c i
  let _ : IsIntegral Y :=
    GeometricallyIntegral.geometrically_isIntegral (f := c) b q d
      (IsPullback.of_hasPullback b c).flip
  let _ : IsProper d := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback b c).flip inferInstance
  let _ : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback b c).flip inferInstance
  let _ : Algebra κ Y.functionField := (baseToFunctionField d).toAlgebra
  let M := CurveModel.ofSmoothProperCurve d
  have hCart := coefficientBaseChange_isPullback b c i
  let hj : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hCart.flip inferInstance
  let e := pullbackSymmetry b c
  let M' (t : T) := baseChangeBoundarySection c b (m t) (hm t)
  let n (t : T) : Spec (.of κ) ⟶ Y := M' t ≫ e.inv
  have hn (t : T) : n t ≫ d = 𝟙 _ := by
    change (M' t ≫ e.inv) ≫ pullback.fst b c = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_fst]
    exact baseChangeBoundarySection_snd c b (m t) (hm t)
  have hnE (t : T) : n t ≫ e.hom = M' t := by
    dsimp only [n]
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  have hpoint (t : T) (z : Spec (.of κ)) : e.hom (n t z) = M' t z :=
    congrArg (fun f : Spec (.of κ) ⟶ pullback c b => f z) (hnE t)
  have hrange (t : T) : Set.range (n t) = q ⁻¹' Set.range (m t) := by
    ext y
    have hq : e.hom ≫ pullback.fst c b = q := pullbackSymmetry_hom_comp_fst b c
    have hval : pullback.fst c b (e.hom y) = q y :=
      congrArg (fun a : Y ⟶ C => a y) hq
    change y ∈ Set.range (n t) ↔ q y ∈ Set.range (m t)
    rw [← hval]
    change y ∈ Set.range (n t) ↔ e.hom y ∈ (pullback.fst c b) ⁻¹' Set.range (m t)
    rw [← baseChangeBoundarySection_range c b (m t) (hm t)]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, (hpoint t z).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, e.hom.homeomorph.injective ((hpoint t z).trans hz)⟩
  have hChart : Set.range j = q ⁻¹' Set.range i := by
    let u := hCart.isoPullback.hom
    have hu : Function.Surjective (fun x => u x) := u.homeomorph.surjective
    have hProj : u ≫ pullback.fst q i = j := hCart.isoPullback_hom_fst
    rw [← hProj]
    exact (Function.Surjective.range_comp hu (pullback.fst q i)).trans
      (Scheme.Pullback.range_fst q i)
  have hN : (Set.range j)ᶜ = ⋃ t, Set.range (n t) := by
    rw [hChart, ← Set.preimage_compl, hMarks, Set.preimage_iUnion]
    exact congrArg (fun A : T → Set Y => ⋃ t, A t) (funext fun t => (hrange t).symm)
  have hInj : Function.Injective (fun t => n t (IsLocalRing.closedPoint κ)) := by
    intro t l htl
    by_contra hne
    have ht : n t (IsLocalRing.closedPoint κ) ∈ q ⁻¹' Set.range (m t) :=
      (hrange t) ▸ Set.mem_range_self _
    have hl : n l (IsLocalRing.closedPoint κ) ∈ q ⁻¹' Set.range (m l) :=
      (hrange l) ▸ Set.mem_range_self _
    change n t (IsLocalRing.closedPoint κ) = n l (IsLocalRing.closedPoint κ) at htl
    have hmem : n t (IsLocalRing.closedPoint κ) ∈ q ⁻¹' Set.range (m l) := by
      rw [htl]
      exact hl
    exact Set.disjoint_left.mp (hDisj t l hne) ht hmem
  let jM : pullback b (i ≫ c) ⟶ M.C := j
  let _ : IsOpenImmersion jM := hj
  let nM (t : T) : Spec (.of κ) ⟶ M.C := n t
  exact (Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k κ c i)).trans
    (natCard_openBoundaryPlaces_of_splitSections M jM nM hn hInj hN)

end AnabelianGeometry.FiniteField
