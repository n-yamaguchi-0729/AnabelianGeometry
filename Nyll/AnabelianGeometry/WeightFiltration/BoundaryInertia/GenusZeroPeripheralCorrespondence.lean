module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GenusZeroPeripheralModel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelBoundaryLabels
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalGenusZeroFiniteModelSupply
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GenusZeroPeripheralModelFromFinite
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalPeripheralOutputFromFiniteModels

/-! # Peripheral correspondence for the original genus-zero curves -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

local instance compactGenusZeroPeripheralPairKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (r : P →ₜ* Γ) :
    CompactSpace r.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker r).isClosedEmbedding_subtypeVal.compactSpace

/-- At the aligned original points, the correspondence applies to each marked group isomorphism
and to arbitrary choices of maximal geometric normalization primes. -/
theorem exists_genusZeroPeripheralCorrespondence
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Λ₁ Λ₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    (x : Spec (.of Λ₁) ⟶ X.toScheme) (y : Spec (.of Λ₂) ⟶ Y.toScheme)
    (ell : ℕ) [Fact ell.Prime] :
    let Ω₁ := AlgebraicClosure X.toScheme.functionField
    let Ω₂ := AlgebraicClosure Y.toScheme.functionField
    let κ := AlgebraicClosure k
    ∃ (E : FiniteGaloisIntermediateField k κ)
      (M₁ : GenusZeroFiniteRationalModel k E X.compactificationToBase X.openCurve)
      (M₂ : GenusZeroFiniteRationalModel k E Y.compactificationToBase Y.openCurve)
      (P : GenusZeroPeripheralModel X x Ω₁) (Q : GenusZeroPeripheralModel Y y Ω₂),
      P.chart = finiteRationalModelBoundaryChart k E κ X.toBase M₁.labels M₁.openIso M₁.openBase ∧
      Q.chart = finiteRationalModelBoundaryChart k E κ Y.toBase M₂.labels M₂.openIso M₂.openBase ∧
      P.correspondence Q ell := by
  intro Ω₁ Ω₂ κ
  obtain ⟨E, M₁, M₂, h₁, h₂⟩ := exists_genusZeroFiniteRationalModelInputs k
    X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve
    X.openNonempty Y.openNonempty X.genusZero Y.genusZero X.hyperbolic Y.hyperbolic x y ell
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let : Field.FG E :=
    FieldTheory.fg_of_finiteDimensional k E (inferInstance : Field.FG k)
  let : IsAlgClosure E κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) (L := E) (A := κ)⟩
  let : IsSepClosure E κ := inferInstance
  let : T2Space Gal(κ/E.toIntermediateField) := krullTopology_t2
    (K := E.toIntermediateField) (L := κ)
  let : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  refine ⟨E, M₁, M₂, ?_⟩
  apply with_genusZeroPeripheralModel_of_finiteModel X x E.toIntermediateField M₁ ell h₁
  intro O₁ K₁ Mx f₁ T₁ Jκ₁ B₁ U₁ V₁ jV₁ j₁ t₁ aV₁ _aV₁ aU₁ torsV₁ torsU₁ hV₁ hU₁
    a₀₁ aκ₁ _a₀₁ _aκ₁ u₁ v₁ u₀₁ tower₁ openJ₁ compU₁ eC₁ heC₁ hproj₁ hbase₁
    hC₁ hGeneric₁ hb₁ ha₁ path₁ hpath₁ P₁ q₁ r₁ qV₁ F₁ H₁ i₁ hG₁ S₁ c₁ δ₁ hlab₁ hmk₁ hr₁
  apply with_genusZeroPeripheralModel_of_finiteModel Y y E.toIntermediateField M₂ ell h₂
  intro O₂ K₂ My f₂ T₂ Jκ₂ B₂ U₂ V₂ jV₂ j₂ t₂ aV₂ _aV₂ aU₂ torsV₂ torsU₂ hV₂ hU₂
    a₀₂ aκ₂ _a₀₂ _aκ₂ u₂ v₂ u₀₂ tower₂ openJ₂ compU₂ eC₂ heC₂ hproj₂ hbase₂
    hC₂ hGeneric₂ hb₂ ha₂ path₂ hpath₂ P₂ q₂ r₂ qV₂ F₂ H₂ i₂ hG₂ S₂ c₂ δ₂ hlab₂ hmk₂ hr₂
  refine ⟨P₁, P₂, rfl, rfl, ?_⟩
  have hi := nativeConstantCoverRestriction_injective k κ E.toIntermediateField
  obtain ⟨n₁, l₁, qc₁, qs₁⟩ := @rationalOriginalChart_geometry κ _ U₁ _ compU₁ j₁ openJ₁
  obtain ⟨n₂, l₂, qc₂, qs₂⟩ := @rationalOriginalChart_geometry κ _ U₂ _ compU₂ j₂ openJ₂
  let : IsNormalIntegral U₁ := n₁
  let : IsNormalIntegral U₂ := n₂
  let : IsLocallyNoetherian U₁ := l₁
  let : IsLocallyNoetherian U₂ := l₂
  let : CompactSpace U₁ := compU₁
  let : CompactSpace U₂ := compU₂
  let : Algebra V₁.functionField O₁ := aV₁
  let : Algebra V₂.functionField O₂ := aV₂
  let : IsAlgClosure V₁.functionField O₁ := hV₁
  let : IsAlgClosure V₂.functionField O₂ := hV₂
  let : Algebra k O₁ := a₀₁
  let : Algebra k O₂ := a₀₂
  let : Algebra κ O₁ := aκ₁
  let : Algebra κ O₂ := aκ₂
  let : IsScalarTower k κ O₁ := tower₁
  let : IsScalarTower k κ O₂ := tower₂
  have h := originalModel_markedPeripheralOutput_of_finiteModels k E κ
    X.compactificationToBase Y.compactificationToBase X.openCurve.ι Y.openCurve.ι
    eC₁ eC₂ heC₁ heC₂ M₁.labels M₂.labels M₁.card_ge_three M₂.card_ge_three
    B₁ B₂ O₁ O₂ ell H₁ i₁ hi hG₁ hG₂ S₁ S₂ c₁ c₂ δ₁ δ₂ hlab₁ hlab₂ hmk₁ hmk₂
    qc₁ qs₁ qc₂ qs₂ hproj₁ hproj₂ hbase₁ hbase₂ hr₁ hr₂
  unfold GenusZeroPeripheralModel.correspondence
  with_reducible exact h

end AnabelianGeometry.WeightFiltration
