/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.FinitelyGenerated.PointedBoundaryGrowth
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.EtaleMixedCurveType
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepAffineReconstruction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepOriginalGeometricAction

/-! # Three-step realization with the given coefficient field and open immersions -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

attribute [local instance] threeStepOpenSubgroupTopologicalGroup
  threeStepOpenSubgroupCompact threeStepKernelCompact

/-- For an arbitrary characteristic-zero closure, a marked mixed equivalence preserves
the existence of punctures on a hyperbolic curve. Thus both opens in the punctured
case are affine, even if they were given by arbitrary immersion maps. -/
theorem affine_of_markedMixed_of_positive_boundary
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ))
    (hpos : 0 < Nat.card (GeometricBoundaryPoint k K c j))
    (σ : Set ℕ) (hσ : ∃ ℓ ∈ σ, ℓ.Prime) :
    let p := arithmeticFundamentalGroupHom k K (j ≫ c) x
    let q := arithmeticFundamentalGroupHom k K (i ≫ d) y
    OverQuotientEquiv (arithmeticProjection σ p).toMonoidHom
      (arithmeticProjection σ q).toMonoidHom → IsAffine X ∧ IsAffine Y := by
  intro p q e
  let : IsAlgClosure k K := ⟨inferInstance, inferInstance⟩
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  let : IsIntegral D := GeometricallyIntegral.isIntegral_of_subsingleton d
  let a := tameArithmeticProjection k K c j x
  let b := tameArithmeticProjection k K d i y
  let s := (etaleToTameOverEquivOfCharZero k K c j x).mixed σ p a
  let t := (etaleToTameOverEquivOfCharZero k K d i y).mixed σ q b
  let T := s.symm.trans (e.trans t)
  have h : 2 < 2 * SmoothProperCurve.geometricGenus k c +
      Nat.card (GeometricBoundaryPoint k K c j) := by omega
  have ht := (tameMarked_hyperbolic_iff_and_type_of_charZero
    k K c d j i x y σ Set.univ (Set.subset_univ _) hσ
    (TwoPrimeSet.outerUnivEquivOfMixed σ a b T.val)
    (TwoPrimeSet.outerUnivEquivOfMixed_over_base σ a b T.val T.property)).2 h
  have hr : Nat.card (GeometricBoundaryPoint k K c j) =
      Nat.card (GeometricBoundaryPoint k K d i) := congrArg Prod.snd ht
  have hy : 0 < Nat.card (GeometricBoundaryPoint k K d i) := hr ▸ hpos
  exact ⟨isAffine_of_nonempty_curve_boundary k K c j
      ((geometricBoundaryPoint_nonempty_iff_range_compl k K c j).mp
        (Nat.card_pos_iff.mp hpos).1),
    isAffine_of_nonempty_curve_boundary k K d i
      ((geometricBoundaryPoint_nonempty_iff_range_compl k K d i).mp
        (Nat.card_pos_iff.mp hy).1)⟩

/-- A marked arithmetic three-step comparison acts on geometric abelianizations by
a curve isomorphism for every hyperbolic type. In type (1,1) we pass to matched normal
covers at the prescribed points. Otherwise the mixed comparison already suffices. -/
theorem exists_finitelyGeneratedIso_realizing_threeStep_of_hyperbolic
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ))
    (σ : Set ℕ) (hσ : ∃ ℓ ∈ σ, ℓ.Prime) :
    let b := Spec.algebraMap k K
    let f := j ≫ c
    let g := i ≫ d
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hIntV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let x₀ := x ≫ pullback.snd b f
    let y₀ := y ≫ pullback.snd b g
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q := arithmeticFundamentalGroupHom k K g y₀
    ∀ (Φ : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker)
      (hΦ : ∀ z, arithmeticThreeStepProjection q (Φ z) = arithmeticThreeStepProjection p z),
    ∃ (I : X ≅ Y) (hI : I.hom ≫ g = f),
      let Ibar := coefficientBaseChangeSchemeIso b f g I hI
      ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y, ∀ z,
        geometricAbelianMap x y Ibar.hom t z =
          geometricAbelianEquivOfMixed k K f g x y σ (mixedEquivOfThreeStep σ p q Φ hΦ)
            (mixedEquivOfThreeStep_over_base σ p q Φ hΦ) z := by
  intro b f g U V hU hV M N Ω Λ hIrrU hIrrV algU algV x y x₀ y₀ p q Φ hΦ
  let ψ := mixedEquivOfThreeStep σ p q Φ hΦ
  have hψ := mixedEquivOfThreeStep_over_base σ p q Φ hΦ
  by_cases hType : (SmoothProperCurve.geometricGenus k c,
      Nat.card (GeometricBoundaryPoint k K c j)) = (1, 1)
  case neg =>
    let : GeometricallyConnected c := GeometricallyIrreducible.geometricallyConnected c
    let : GeometricallyConnected d := GeometricallyIrreducible.geometricallyConnected d
    have hCard := geometricBoundaryPoint_card_eq_literalComplement k K c j
    have h : 2 < 2 * SmoothProperCurve.geometricGenus k c +
        Nat.card (GeometricBoundaryPoint k K c j) := by omega
    rw [hCard] at h hType
    obtain ⟨I, ⟨hI, t, ht⟩, _⟩ := finitelyGeneratedMixedHyperbolicReconstruction_of_isSepClosure
      k K c d j i h hType σ hσ ψ hψ
    exact ⟨I, hI, t, ht⟩
  have hCard : Nat.card (GeometricBoundaryPoint k K c j) = 1 := congrArg Prod.snd hType
  have hpos : 0 < Nat.card (GeometricBoundaryPoint k K c j) := by omega
  have hsmall : Nat.card (GeometricBoundaryPoint k K c j) ≤ 2 := by omega
  obtain ⟨hX, hY⟩ := affine_of_markedMixed_of_positive_boundary k K c d j i x₀ y₀
    hHyper hpos σ hσ ⟨ψ, hψ⟩
  let : IsAffine X := hX
  let : IsAffine Y := hY
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  let : IsIntegral D := GeometricallyIntegral.isIntegral_of_subsingleton d
  let : GeometricallyConnected f := GeometricallyIntegral.geometricallyConnected_of_open j c
  let : GeometricallyConnected g := GeometricallyIntegral.geometricallyConnected_of_open i d
  let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 j c
  let : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 i d
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  let : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral f
  let : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral g
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  let : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  let : QuasiCompact i := quasiCompact_of_compactSpace i
  let : QuasiSeparated i := inferInstance
  obtain ⟨A₀, hA₀, hP, w, H, hw, hFirst, hData⟩ :=
    exists_pointed_threeStep_growthCover k K c j x hpos hsmall hHyper
  let A := (FiniteEtale.pullback j).obj A₀
  let : IsGalois A := hP
  let : IsIntegral A₀.left := hA₀
  let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  let ca₀ : A₀.left ⟶ Spec (.of k) := A₀.hom ≫ c
  let : Algebra k A₀.left.functionField := (baseToFunctionField ca₀).toAlgebra
  let E := algebraicClosure k A₀.left.functionField
  obtain ⟨hE, cA, ρ, hca, hProper, hSmooth, hGeom, hGeomA, hThreeA⟩ := hData
  let : Module.Finite k E := hE
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let : Field.FG E := FieldTheory.fg_of_finiteDimensional k E inferInstance
  let : Algebra E K := ρ.toRingHom.toAlgebra
  let : IsScalarTower k E K := IsScalarTower.of_algHom ρ
  let : IsSepClosure E K :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E K⟩
  let : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  let jA : A.left ⟶ A₀.left := pullback.fst A₀.hom j
  let : IsOpenImmersion jA := inferInstanceAs (IsOpenImmersion (pullback.fst A₀.hom j))
  let : IsProper cA := hProper
  let : SmoothOfRelativeDimension 1 cA := hSmooth
  let : GeometricallyIntegral cA := hGeom
  let : GeometricallyIntegral (jA ≫ cA) := hGeomA
  let : GeometricallyConnected (jA ≫ cA) :=
    GeometricallyIrreducible.geometricallyConnected (jA ≫ cA)
  have hcoverA : A.hom ≫ j ≫ c = (jA ≫ cA) ≫ Spec.algebraMap k E := by
    have hπ : A.hom ≫ j ≫ c = jA ≫ A₀.hom ≫ c :=
      (pullback.condition_assoc (f := A₀.hom) (g := j) c).symm
    exact hπ.trans ((congrArg (jA ≫ ·) hca.symm).trans
      (Category.assoc jA cA (Spec.algebraMap k E)).symm)
  let : H.toOpenSubgroup.toSubgroup.Normal := H.isNormal'
  have hw' : MulAction.stabilizer π₁ᵉᵗ(x₀) w =
      (threeStepCoverPreimage p H.toOpenSubgroup).toSubgroup := hw.symm
  obtain ⟨B, hB, wB, CB, cB, jB, hProperB, hSmoothB, hGeomB, hOpenB, _, hCoverB, hwB⟩ :=
    exists_matched_normalCover_over_commonConstants k E K f d i A (jA ≫ cA) hcoverA
      x₀ y₀ w Φ hΦ H.toOpenSubgroup hFirst hw'
  let : IsGalois B := hB
  let : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  let : IsFiniteEtale A.hom := A.prop
  let : IsFiniteEtale B.hom := B.prop
  let : IsAffine A.left := isAffine_of_isAffineHom (show A.left ⟶ X from A.hom)
  let : IsAffine B.left := isAffine_of_isAffineHom (show B.left ⟶ Y from B.hom)
  let : IsProper cB := hProperB
  let : SmoothOfRelativeDimension 1 cB := hSmoothB
  let : GeometricallyIntegral cB := hGeomB
  let : IsOpenImmersion jB := hOpenB
  exact exists_finitelyGeneratedIso_of_threeStep_matchedNormalCovers
    k E K c d j i A B cA cB jA jB hcoverA hCoverB hHyper hThreeA
    Φ hΦ H.toOpenSubgroup hFirst w wB hw' hwB σ hσ

end AnabelianGeometry.ArithmeticIsomorphisms
