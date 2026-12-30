/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.LiteralMixedHyperbolicType
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.NonemptyBoundaryPrimeValuation
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.EmptyBoundaryPrimeValuation
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.CommonFiniteGaloisBoundary
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.CommonSplitMarkedModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.ChosenPrimeValuationComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.ProCGroups.Abelian.AbelianModPower

/-! # The geometric isomorphism obtained at a prime-residue valuation -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- Construct a finite-field-of-definition isomorphism whose geometric
abelian action agrees with the input mixed map modulo the prescribed power. -/
theorem exists_finitelyGenerated_geometricIso_modPower_of_mixed_of_hyperbolic
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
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
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hIntV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let Ω₁ := SeparableClosure X.functionField
    let Ω₂ := SeparableClosure Y.functionField
    let m₁ := tameGenericMarking k K f
    let m₂ := tameGenericMarking k K g
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
    let _ : Algebra U.functionField Ω₁ := m₁.fieldAlgebra
    let _ : Algebra V.functionField Ω₂ := m₂.fieldAlgebra
    let x := U.genericExtensionMorphism Ω₁
    let y := V.genericExtensionMorphism Ω₂
    let p₁ := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let p₂ := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    let B₁ := {z : (pullback b c : Scheme) // z ∉ Set.range (coefficientModelMap b c j)}
    (2 < 2 * SmoothProperCurve.geometricGenus k c + Nat.card B₁) →
    (SmoothProperCurve.geometricGenus k c, Nat.card B₁) ≠ (1, 1) →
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
  intro f g b U V hU hV Ω₁ Ω₂ m₁ m₂ hIrrU hIrrV hΩ₁ hΩ₂ x y p₁ p₂ B₁ hHyper hExc
    ℓ hℓ N hN hℓN hFin₁ hFin₂ tau Φ hΦ
  let x₀ := x ≫ pullback.snd b f
  let y₀ := y ≫ pullback.snd b g
  let : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω₁)⟩
  let : Nonempty V := ⟨y (IsLocalRing.closedPoint Ω₂)⟩
  let B₂ := {z : (pullback b d : Scheme) // z ∉ Set.range (coefficientModelMap b d i)}
  have hType := literalMixed_curveType_of_hyperbolic k K c d j i x₀ y₀ tau
    ⟨ℓ, Set.mem_singleton ℓ, hℓ⟩ Φ hΦ hHyper
  have hGenus : SmoothProperCurve.geometricGenus k c = SmoothProperCurve.geometricGenus k d :=
    congrArg Prod.fst hType
  have hCounts : Nat.card B₁ = Nat.card B₂ := congrArg Prod.snd hType
  let M₁ := (Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom))ᶜ
  let M₂ := (Set.range (coefficientModelMap b d i ≫ (pullbackSymmetry b d).hom))ᶜ
  have hSym₁ : Nat.card B₁ = Nat.card M₁ :=
    Nat.card_congr (literalGeometricBoundarySymmetryEquiv b c j)
  have hSym₂ : Nat.card B₂ = Nat.card M₂ :=
    Nat.card_congr (literalGeometricBoundarySymmetryEquiv b d i)
  have hExc₁ : (SmoothProperCurve.geometricGenus k c, Nat.card M₁) ≠ (1, 1) := hSym₁ ▸ hExc
  have hHyper₁ : 2 < 2 * SmoothProperCurve.geometricGenus k c + Nat.card M₁ :=
    hSym₁ ▸ hHyper
  have hHyper₂ : 2 < 2 * SmoothProperCurve.geometricGenus k d + Nat.card M₂ := by
    rw [← hSym₂, ← hCounts, ← hGenus]
    exact hHyper
  obtain ⟨hFiniteM₁, hFiniteM₂, E, m₁E, m₂E, hm₁E, hm₂E, hMarkInj₁, hMarkInj₂,
    hMarkedE₁, hMarkedE₂, hTrivialE⟩ :=
    exists_common_finiteGalois_splitBoundary_and_trivial_modPower k K c d j i x y N
  let : Finite M₁ := hFiniteM₁
  let : Finite M₂ := hFiniteM₂
  have hChosen :
      ∃ (F : FiniteGaloisIntermediateField k K) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      ∃ (p : ℕ) (_hp : p.Prime) (v : Valuation L (WithZero (Multiplicative ℤ))),
        v.IsRankOneDiscrete ∧ Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ¬ p ∣ N ∧ ℓ ≠ p ∧
        let A := v.valuationSubring
        let s := Spec.map (CommRingCat.ofHom (residue A))
        ∃ (left : ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M₁)
          (right : ChosenPlaceOpenCurve (F := L) (A := A) (i ≫ d) M₂),
        MarkedResidueOpenIsomorphismsLift s left.base right.base
          left.boundary.supportComplement.ι right.boundary.supportComplement.ι := by
    by_cases hs : Nonempty M₁
    · exact exists_primeValuation_from_nonemptyBoundary k K E c d j i
        m₁E m₂E hm₁E hm₂E hMarkInj₁ hMarkInj₂ hMarkedE₁ hMarkedE₂
        hs hHyper₁ hHyper₂ ℓ N hN hℓN
    have hEmpty₁ : IsEmpty M₁ := ⟨fun z => hs ⟨z⟩⟩
    have hZero₁ : Nat.card M₁ = 0 :=
      Nat.eq_zero_of_not_pos (fun hz => hs (Nat.card_pos_iff.mp hz).1)
    have hZero₂ : Nat.card M₂ = 0 := by
      rw [← hSym₂, ← hCounts, hSym₁, hZero₁]
    have hEmpty₂ : IsEmpty M₂ := by
      constructor
      intro z
      have hz : 0 < Nat.card M₂ := Nat.card_pos_iff.mpr ⟨⟨z⟩, hFiniteM₂⟩
      exact (Nat.ne_of_gt hz) hZero₂
    have hGC : 2 ≤ SmoothProperCurve.geometricGenus k c := by omega
    have hGD : 2 ≤ SmoothProperCurve.geometricGenus k d := hGenus ▸ hGC
    obtain ⟨F, hEF, p, hp, v, hv, hz, hn, hℓp, -, models⟩ :=
      exists_primeValuation_from_emptyBoundary k K E c d j i
        hEmpty₁ hEmpty₂ hGC hGD ℓ N hN hℓN
    exact ⟨F, hEF, p, hp, v, hv, hz, hn, hℓp, models⟩
  obtain ⟨F, hEF, p, hp, v, hv, ⟨e⟩, hpN, hℓp, left, right, hOpenLift⟩ := hChosen
  let : Fact p.Prime := ⟨hp⟩
  let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
  let : Module.Finite k L := F.finiteDimensional
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let : v.IsRankOneDiscrete := hv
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
  have hGeom := exists_primeValuation_geometricIso_modPower_of_hyperbolic
    (k := k) (K := K) (F := L) v c d j i m₁ m₂
    left.genericBase right.genericBase left.toOriginal right.toOriginal
    left.originalCartesian right.originalCartesian left.base right.base
    left.boundary right.boundary left.toIntegral right.toIntegral
    left.integralCartesian right.integralCartesian hHyper₁ hHyper₂ hExc₁
    left.marks right.marks left.sectionOf right.sectionOf left.distinct right.distinct
    left.support right.support p ℓ N hℓ e hℓp hpN hOpenLift Φ hΦ hTrivialL
  obtain ⟨J, hJ, t, hCompare⟩ := hGeom
  exact ⟨F, J, hJ, t, hCompare⟩

/-- Specialization for three or more punctures or type (1,2). -/
theorem exists_finitelyGenerated_geometricIso_modPower_of_mixed_of_three_or_type_one_two
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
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
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hIntV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let Ω₁ := SeparableClosure X.functionField
    let Ω₂ := SeparableClosure Y.functionField
    let m₁ := tameGenericMarking k K f
    let m₂ := tameGenericMarking k K g
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
    let _ : Algebra U.functionField Ω₁ := m₁.fieldAlgebra
    let _ : Algebra V.functionField Ω₂ := m₂.fieldAlgebra
    let x := U.genericExtensionMorphism Ω₁
    let y := V.genericExtensionMorphism Ω₂
    let p₁ := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let p₂ := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    let B₁ := {z : (pullback b c : Scheme) // z ∉ Set.range (coefficientModelMap b c j)}
    (3 ≤ Nat.card B₁ ∨ (SmoothProperCurve.geometricGenus k c, Nat.card B₁) = (1, 2)) →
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
  intro f g b U V hU hV Ω₁ Ω₂ m₁ m₂ hIrrU hIrrV hΩ₁ hΩ₂ x y p₁ p₂ B₁ hChoice
  exact exists_finitelyGenerated_geometricIso_modPower_of_mixed_of_hyperbolic
    k K c d j i (hyperbolic_of_three_or_type_one_two _ _ hChoice)
    (not_one_one_of_three_or_type_one_two _ _ hChoice)

/-- Construct a finite-field-of-definition isomorphism whose geometric
abelian action agrees with the input mixed map modulo the prescribed power. -/
theorem exists_finitelyGenerated_geometricIso_modPower_of_mixed
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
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
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hIntV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let Ω₁ := SeparableClosure X.functionField
    let Ω₂ := SeparableClosure Y.functionField
    let m₁ := tameGenericMarking k K f
    let m₂ := tameGenericMarking k K g
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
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
  intro f g b U V hU hV Ω₁ Ω₂ m₁ m₂ hIrrU hIrrV hΩ₁ hΩ₂ x y p₁ p₂ B₁ hCard
  exact exists_finitelyGenerated_geometricIso_modPower_of_mixed_of_three_or_type_one_two
    k K c d j i (Or.inl hCard)

end AnabelianGeometry.WeightFiltration
