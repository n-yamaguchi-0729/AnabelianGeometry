/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedExtensions
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepSourceGrowth
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepThreeBoundary
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepCommonCovers
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldMatchedCoverSameConstants
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepActionInjectivity
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoverPointStabilizerAfterPath
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCongr

/-! # Three-step reconstruction of affine hyperbolic curves over finitely generated fields -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

attribute [local instance] threeStepOpenSubgroupTopologicalGroup
  threeStepOpenSubgroupCompact threeStepKernelCompact

/-- The geometrically three-step solvable quotient of an affine hyperbolic
curve over a finitely generated characteristic-zero field gives the full
geometric abelian action of a unique isomorphism. The normal cover handles
both one and two geometric punctures. -/
theorem finitelyGeneratedEtaleThreeStepAffineCurveReconstruction
    (k : Type) [Field k] [CharZero k] [Field.FG k] {C D : Scheme} [IsIntegral C] [IsIntegral D]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (U : C.Opens) (V : D.Opens) [IsAffine U] [IsAffine V]
    (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty) :
    let K := AlgebraicClosure k
    let _ : Nonempty U := hU.to_subtype
    let _ : Nonempty V := hV.to_subtype
    let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    let _ : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
    let f := U.ι ≫ c
    let g := V.ι ≫ d
    let b := Spec.algebraMap k K
    let Xbar := (pullback b f : Scheme)
    let Ybar := (pullback b g : Scheme)
    let hIntXbar : IsIntegral Xbar := originalGeometricOpen_isIntegral k K c U.ι
    let hIntYbar : IsIntegral Ybar := originalGeometricOpen_isIntegral k K d V.ι
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let Ω := SeparableClosure (U : Scheme).functionField
    let Λ := SeparableClosure (V : Scheme).functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntXbar
    let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntYbar
    let _ : Algebra Xbar.functionField Ω := M.fieldAlgebra
    let _ : Algebra Ybar.functionField Λ := N.fieldAlgebra
    let x := Xbar.genericExtensionMorphism Ω
    let y := Ybar.genericExtensionMorphism Λ
    let x₀ := x ≫ pullback.snd b f
    let y₀ := y ≫ pullback.snd b g
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q := arithmeticFundamentalGroupHom k K g y₀
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    ∀ Ψ : OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
        (arithmeticThreeStepProjection q).toMonoidHom,
    ∃! I : (U : Scheme) ≅ V,
      ∃ hI : I.hom ≫ g = f,
        let Ibar := coefficientBaseChangeSchemeIso b f g I hI
        ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
          ∀ z, geometricAbelianMap x y Ibar.hom t z =
            geometricAbelianActionOfThreeStepOuter k K f g x y sigma Ψ z := by
  intro K hUnonempty hVnonempty hUi hVi f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ p q
    hHyper sigma hPrimes Ψ
  let : GeometricallyConnected c := GeometricallyIrreducible.geometricallyConnected c
  let : GeometricallyConnected d := GeometricallyIrreducible.geometricallyConnected d
  have hCount := geometricBoundaryPoint_card_eq_literalComplement k K c U.ι
  by_cases hThree : 3 ≤ Nat.card (GeometricBoundaryPoint k K c U.ι)
  · exact finitelyGeneratedThreeStepReconstruction_of_threeBoundary k c d U.ι V.ι
      (hCount ▸ hThree) sigma hPrimes Ψ
  have hSmall : Nat.card (GeometricBoundaryPoint k K c U.ι) ≤ 2 := by omega
  induction Ψ using Quotient.inductionOn with
  | h rep =>
    change ∃! I : (U : Scheme) ≅ V,
      ∃ hI : I.hom ≫ g = f,
        let Ibar := coefficientBaseChangeSchemeIso b f g I hI
        ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
          ∀ z, geometricAbelianMap x y Ibar.hom t z =
            geometricAbelianActionOfThreeStepOuter k K f g x y sigma (OuterEquiv.mk rep) z
    rw [geometricAbelianActionOfThreeStepOuter_mk]
    let Φ := rep.val
    let hΦ := rep.property
    let : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion U.ι c
    let : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
    let : GeometricallyConnected f := GeometricallyIrreducible.geometricallyConnected f
    let : GeometricallyConnected g := GeometricallyIrreducible.geometricallyConnected g
    let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 U.ι c
    let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
    let : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 V.ι d
    let : Smooth g := SmoothOfRelativeDimension.smooth 1 g
    let : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral f
    let : IsNormalIntegral V := Smooth.isNormalIntegral_of_isIntegral g
    let : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
    let : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
    let : QuasiCompact V.ι := quasiCompact_of_compactSpace V.ι
    let : QuasiSeparated V.ι := inferInstance
    obtain ⟨Ω', hΩ', hsΩ', z, A₀, _, hA₀int, hP₀, a, H, ha, hFirst, hData⟩ :=
      exists_threeStep_sourceGrowthCover_of_charZero k K c U hU hSmall hHyper
    let : Field Ω' := hΩ'
    let : IsSepClosed Ω' := hsΩ'
    let A := (FiniteEtale.pullback U.ι).obj A₀
    let : IsGalois A := hP₀
    let : IsIntegral A₀.left := hA₀int
    let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let ca₀ : A₀.left ⟶ Spec (.of k) := A₀.hom ≫ c
    let : Algebra k A₀.left.functionField := (baseToFunctionField (C := A₀.left) ca₀).toAlgebra
    let E := algebraicClosure k A₀.left.functionField
    obtain ⟨hE, cA, σ, hca, hProper, hSmooth, hGeom, _, _, hGeomA, hThreeA⟩ := hData
    let : Module.Finite k E := hE
    let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
    let : Field.FG E := FieldTheory.fg_of_finiteDimensional k E inferInstance
    let : Algebra E K := σ.toRingHom.toAlgebra
    let : IsScalarTower k E K := IsScalarTower.of_algHom σ
    let : IsSepClosure E K :=
      ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E K⟩
    let : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
    let jA : A.left ⟶ A₀.left := pullback.fst A₀.hom U.ι
    let : IsOpenImmersion jA := inferInstanceAs (IsOpenImmersion (pullback.fst A₀.hom U.ι))
    let : IsProper cA := hProper
    let : SmoothOfRelativeDimension 1 cA := hSmooth
    let : GeometricallyIntegral cA := hGeom
    let : GeometricallyIntegral (jA ≫ cA) := hGeomA
    let : GeometricallyConnected (jA ≫ cA) :=
      GeometricallyIrreducible.geometricallyConnected (jA ≫ cA)
    have hcoverA : A.hom ≫ U.ι ≫ c = (jA ≫ cA) ≫ Spec.algebraMap k E := by
      have hπ : A.hom ≫ U.ι ≫ c = jA ≫ A₀.hom ≫ c :=
        (pullback.condition_assoc (f := A₀.hom) (g := U.ι) c).symm
      have hcomp : jA ≫ A₀.hom ≫ c = jA ≫ (cA ≫ Spec.algebraMap k E) :=
        congrArg (jA ≫ ·) hca.symm
      exact hπ.trans (hcomp.trans (Category.assoc jA cA (Spec.algebraMap k E)).symm)
    let pOld := arithmeticFundamentalGroupHom k K f z
    obtain ⟨s, hs⟩ := exists_arithmetic_preserving_fiberIso k K f x₀ z
    let β := arithmeticThreeStepCongr p pOld (continuousConjAut s) hs
    have hβ (r) : arithmeticThreeStepProjection pOld (β r) = arithmeticThreeStepProjection p r :=
      arithmeticThreeStepCongr_over_base p pOld (continuousConjAut s) hs r
    let H₁ := preimageOpenSubgroup (ContinuousMonoidHom.ofClass β) H.toOpenSubgroup
    let : H₁.toSubgroup.Normal :=
      H.isNormal'.comap β.toMulEquiv.toMonoidHom
    have hFirst₁ : arithmeticFirstKernel (arithmeticThreeStepProjection p).ker ≤ H₁.toSubgroup := by
      have hβ' (r) : arithmeticThreeStepProjection p (β.symm r) =
          arithmeticThreeStepProjection pOld r :=
        (hβ (β.symm r)).symm.trans (congrArg (arithmeticThreeStepProjection pOld)
          (β.apply_symm_apply r))
      exact transportThreeStepCover_first pOld p β.symm hβ' H.toOpenSubgroup hFirst
    let w := (s.app A).inv a
    have hw : MulAction.stabilizer π₁ᵉᵗ(x₀) w = (threeStepCoverPreimage p H₁).toSubgroup := by
      calc
        _ = (MulAction.stabilizer π₁ᵉᵗ(z) a).comap (continuousConjAut s).toMulEquiv.toMonoidHom :=
          stabilizer_of_fiberIso_inv A x₀ z s a
        _ = _ := by
          have hPre : (threeStepCoverPreimage pOld H.toOpenSubgroup).toSubgroup =
              MulAction.stabilizer π₁ᵉᵗ(z) a := ha
          exact (congrArg (fun S => S.comap (continuousConjAut s).toMulEquiv.toMonoidHom)
            hPre.symm).trans (threeStepCoverPreimage_arithmeticThreeStepCongr p pOld
              (continuousConjAut s) hs H.toOpenSubgroup).symm
    obtain ⟨B, hB, wB, CB, cB, jB, hProperB, hSmoothB, hGeomB, hOpenB, _, hCoverB, hwB⟩ :=
      exists_matched_normalCover_over_commonConstants k E K f d V.ι A (jA ≫ cA) hcoverA
        x₀ y₀ w Φ hΦ H₁ hFirst₁ hw
    let : IsGalois B := hB
    let : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
    let : IsFiniteEtale A.hom := A.prop
    let : IsFiniteEtale B.hom := B.prop
    let : IsAffine A.left := isAffine_of_isAffineHom (show A.left ⟶ U from A.hom)
    let : IsAffine B.left := isAffine_of_isAffineHom (show B.left ⟶ V from B.hom)
    let : IsProper cB := hProperB
    let : SmoothOfRelativeDimension 1 cB := hSmoothB
    let : GeometricallyIntegral cB := hGeomB
    let : IsOpenImmersion jB := hOpenB
    have hexists := exists_finitelyGeneratedIso_of_threeStep_matchedNormalCovers
      k E K c d U.ι V.ι A B cA cB jA jB hcoverA hCoverB hHyper hThreeA
      Φ hΦ H₁ hFirst₁ w wB hw hwB sigma hPrimes
    obtain ⟨I, hI, t, ht⟩ := hexists
    refine ⟨I, ⟨hI, t, ht⟩, ?_⟩
    intro J hJ
    obtain ⟨hJ, tJ, hJAb⟩ := hJ
    let : IsSepClosure Xbar.functionField Ω := M.geometricClosure
    let : CompactSpace Xbar := inferInstanceAs (CompactSpace (pullback b f : Scheme))
    exact originalSchemeIso_eq_of_geometricAbelianAction_eq_of_affineHyperbolic
      c U.ι g y J I hJ hI _ tJ t hHyper hJAb ht

/-- The number-field entry for the same construction. -/
alias numberFieldEtaleThreeStepAffineCurveReconstruction :=
  finitelyGeneratedEtaleThreeStepAffineCurveReconstruction

end AnabelianGeometry.ArithmeticIsomorphisms
