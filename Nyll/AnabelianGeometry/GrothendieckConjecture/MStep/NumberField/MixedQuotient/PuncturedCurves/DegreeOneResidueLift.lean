/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.CommonFiniteGaloisBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.ActualPoleCharts
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.CommonSplitMarkedModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.CommonMarkedParameterModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.ChosenDegreeOnePlaceModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.ChosenPlaceComparison
public import Nyll.GaloisCohomology.FieldTheory.NumberFieldFiniteGeneration
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.ProCGroups.Abelian.AbelianModPower

/-! # The geometric isomorphism obtained at a degree-one place -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms
open NumberField IsDedekindDomain
open ClassFieldTower.Martinet.Shafarevich RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

/-- Construct a finite-field-of-definition isomorphism whose geometric
abelian action agrees with the input mixed map modulo the prescribed power. -/
theorem exists_numberField_geometricIso_modPower_of_mixed
    (k K : Type) [Field k] [NumberField k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i] :
    let f := j ≫ c
    let g := i ≫ d
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    let _ : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let _ : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let Ω₁ := SeparableClosure X.functionField
    let Ω₂ := SeparableClosure Y.functionField
    let m₁ := tameGenericMarking k K f
    let m₂ := tameGenericMarking k K g
    let _ : Algebra U.functionField Ω₁ := m₁.fieldAlgebra
    let _ : Algebra V.functionField Ω₂ := m₂.fieldAlgebra
    let x := U.genericExtensionMorphism Ω₁
    let y := V.genericExtensionMorphism Ω₂
    let p₁ := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let p₂ := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    let B₁ := {z : (pullback b c : Scheme) // z ∉ Set.range (coefficientModelMap b c j)}
    (3 ≤ Nat.card B₁) →
    ∀ (ℓ : ℕ) (_hℓ : ℓ.Prime) (N : ℕ) (_hN : 0 < N) (_hℓN : ℓ ∣ N),
    ∀ [Finite (abelianModPower (Aut (fiber x)) N)] [Finite (abelianModPower (Aut (fiber y)) N)],
    let tau : Set ℕ := {ℓ}
    ∀ (Φ : ArithmeticQuotient tau p₁.ker ≃ₜ* ArithmeticQuotient tau p₂.ker)
      (hΦ : ∀ z, arithmeticProjection tau p₂ (Φ z) = arithmeticProjection tau p₁ z),
      ∃ (F : FiniteGaloisIntermediateField k K),
        let bF := Spec.algebraMap k F
        ∃ (I : pullback bF f ≅ pullback bF g)
          (hI : I.hom ≫ pullback.fst bF g = pullback.fst bF f),
        let J := constantCoverIsoScalarExtension k F K f g I hI
        ∃ t : fiber (x ≫ J.hom) ≅ fiber y, ∀ v,
          let q := QuotientGroup.mk'
            (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) N).range
          q (geometricAbelianMap x y J.hom t v) =
            q (geometricAbelianEquivOfMixed k K f g x y tau Φ hΦ v) := by
  intro f g b U V hU hV Ω₁ Ω₂ m₁ m₂ hΩ₁ hΩ₂ x y p₁ p₂ B₁ hCard
    ℓ hℓ N hN hℓN hFin₁ hFin₂ tau Φ hΦ
  let x₀ := x ≫ pullback.snd b f
  let y₀ := y ≫ pullback.snd b g
  let : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω₁)⟩
  let : Nonempty V := ⟨y (IsLocalRing.closedPoint Ω₂)⟩
  let B₂ := {z : (pullback b d : Scheme) // z ∉ Set.range (coefficientModelMap b d i)}
  have hNumerical := markedMixed_geometricGenus_and_boundaryCard k K c d j i x₀ y₀ tau Φ hΦ
  have hCounts : Nat.card B₁ = Nat.card B₂ :=
    literalBoundary_card_eq_of_truncation k K c d j i hCard hNumerical.2.1
  let M₁ := (Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom))ᶜ
  let M₂ := (Set.range (coefficientModelMap b d i ≫ (pullbackSymmetry b d).hom))ᶜ
  have hSym₁ : Nat.card B₁ = Nat.card M₁ :=
    Nat.card_congr (literalGeometricBoundarySymmetryEquiv b c j)
  have hSym₂ : Nat.card B₂ = Nat.card M₂ :=
    Nat.card_congr (literalGeometricBoundarySymmetryEquiv b d i)
  have hThree₁ : 3 ≤ Nat.card M₁ := hSym₁ ▸ hCard
  have hThree₂ : 3 ≤ Nat.card M₂ := (hCounts.trans hSym₂) ▸ hCard
  obtain ⟨hFiniteM₁, hFiniteM₂, E, m₁E, m₂E, hm₁E, hm₂E, hMarkInj₁, hMarkInj₂,
    hMarkedE₁, hMarkedE₂, hTrivialE⟩ :=
    exists_common_finiteGalois_splitBoundary_and_trivial_modPower k K c d j i x y N
  let : Finite M₁ := hFiniteM₁
  let : Finite M₂ := hFiniteM₂
  let a := Spec.algebraMap k E
  let cE := pullback.snd c a
  let dE := pullback.snd d a
  let jE := coefficientModelMap a c j ≫ (pullbackSymmetry a c).hom
  let iE := coefficientModelMap a d i ≫ (pullbackSymmetry a d).hom
  let : IsOpenImmersion jE := markedCoefficientOpen_isOpenImmersion a c j
  let : IsOpenImmersion iE := markedCoefficientOpen_isOpenImmersion a d i
  let : Nonempty (pullback a f : Scheme) := markedCoefficientOpen_nonempty (E := E) f
  let : Nonempty (pullback a g : Scheme) := markedCoefficientOpen_nonempty (E := E) g
  let : Module.Finite k E := E.finiteDimensional
  let : NumberField E := NumberField.of_module_finite k E
  obtain ⟨R, hR, hFracR, hUnitR, model₁, model₂⟩ :=
    exists_common_coefficient_ring_of_split_sections k K c d E
      m₁E m₂E hm₁E hm₂E hMarkInj₁ hMarkInj₂ N hN.ne'
  let : IsFractionRing R E := hFracR
  obtain ⟨T₀, _, _, hT₀, _, hFracT₀, hUnitT₀, C₀, D₀, hPole₁, hPole₂⟩ :=
    exists_common_markedPoleModels R hR cE dE jE iE m₁E m₂E hm₁E hm₂E
      hMarkedE₁ hMarkedE₂ model₁ model₂ N hUnitR ∅
  let T := T₀.restrictScalars ℤ
  let : IsFractionRing T E := hFracT₀
  obtain ⟨S, hTS, hS, ⟨family⟩⟩ :=
    exists_common_marked_parameter_models E K T hT₀ C₀ D₀
      hThree₁ hThree₂ hPole₁ hPole₂
  obtain ⟨F, hEF, p, hp, v, hv, hDeg, hpN, hℓp, left, right, hOpenLift⟩ :=
    exists_degreeOnePlace_from_parameterFamily k K E T S hTS hS c d j i
      m₁E m₂E hm₁E hm₂E hMarkedE₁ hMarkedE₂ C₀ D₀ family ℓ N hN hℓN
  let : Fact p.Prime := ⟨hp⟩
  let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
  let : Module.Finite k L := F.finiteDimensional
  let : NumberField L := NumberField.of_module_finite k L
  let : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsProper left.base := left.proper
  let : IsProper right.base := right.proper
  let : SmoothOfRelativeDimension 1 left.base := left.smooth
  let : SmoothOfRelativeDimension 1 right.base := right.smooth
  let : GeometricallyConnected left.base := left.connected
  let : GeometricallyConnected right.base := right.connected
  let : IsFiniteEtale (left.boundary.subschemeι ≫ left.base) := left.boundaryEtale
  let : IsFiniteEtale (right.boundary.subschemeι ≫ right.base) := right.boundaryEtale
  have hTrivialL (σ : Gal(K/L)) (z : TopologicalAbelianization (Aut (fiber y))) :
      QuotientGroup.mk' (powMonoidHom N).range
        (geometricAbelianGaloisAction k K Y g y (σ.restrictScalars k) z) =
      QuotientGroup.mk' (powMonoidHom N).range z := by
    let σE : Gal(K/E) := σ.restrictScalars E
    have hσ : σE.restrictScalars k = σ.restrictScalars k := AlgEquiv.ext fun _ => rfl
    rw [← hσ]
    exact (hTrivialE σE).2 z
  have hGeom := exists_chosenPlace_geometricIso_modPower
    (k := k) (K := K) (F := L) v c d j i m₁ m₂
    left.genericBase right.genericBase left.toOriginal right.toOriginal
    left.originalCartesian right.originalCartesian left.base right.base
    left.boundary right.boundary left.toIntegral right.toIntegral
    left.integralCartesian right.integralCartesian hThree₁ hThree₂
    left.marks right.marks left.sectionOf right.sectionOf left.distinct right.distinct
    left.support right.support p ℓ N hℓ hv hDeg hℓp hpN hOpenLift Φ hΦ hTrivialL
  obtain ⟨J, hJ, t, hCompare⟩ := hGeom
  exact ⟨F, J, hJ, t, hCompare⟩

end AnabelianGeometry.WeightFiltration
