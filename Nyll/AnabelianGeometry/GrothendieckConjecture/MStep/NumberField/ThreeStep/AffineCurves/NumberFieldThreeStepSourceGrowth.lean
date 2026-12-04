/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Inertia.NormalCoverBoundary
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.ThreeStep.AffineCurves.ThreeStepAffineCurveReconstruction

/-! # Boundary growth on the original affine curve in characteristic zero -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AlgebraicGeometry.SmoothProperCurve AnabelianGeometry.FiniteField EtaleFundamentalGroups
open NeronModelInfra

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- When the affine hyperbolic curve has one or two punctures, a pointed
normal cover contained in the original three-step quotient has at least
three punctures over its full constants. The cover retains its original
projection and its arithmetic three-step subgroup. -/
theorem exists_threeStep_sourceGrowthCover_of_charZero
    (k K : Type) [Field k] [CharZero k] [Field K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (U : C.Opens) (hU : (U : Set C).Nonempty) [IsAffine U]
    (hsmall : Nat.card (GeometricBoundaryPoint k K c U.ι) ≤ 2)
    (hhyper : 0 < 2 * (geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ)) :
    let _ : Nonempty U := hU.to_subtype
    let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsSepClosed Ω) (z : Spec (.of Ω) ⟶ U)
      (B : FiniteEtale C) (_ : IsGalois B) (hIntegral : IsIntegral B.left),
      let _ : IsIntegral B.left := hIntegral
      let P := (FiniteEtale.pullback U.ι).obj B
      let π := arithmeticFundamentalGroupHom k K (U.ι ≫ c) z
      IsGalois P ∧
      ∃ (y : (fiber z).obj P) (H : OpenNormalSubgroup (ArithmeticThreeStepQuotient π.ker)),
        H.toSubgroup.comap (arithmeticThreeStepMk π.ker).toMonoidHom =
          MulAction.stabilizer π₁ᵉᵗ(z) y ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection π).ker ≤ H.toSubgroup ∧
        let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
        let _ : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
        let E := algebraicClosure k B.left.functionField
        Module.Finite k E ∧ ∃ (cE : B.left ⟶ Spec (.of E)) (σ : E →ₐ[k] K),
          cE ≫ Spec.algebraMap k E = B.hom ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          B.left.fromSpecStalk (genericPoint B.left) ≫ cE = Spec.algebraMap E B.left.functionField ∧
          SmoothOfRelativeDimension 1 (pullback.fst B.hom U.ι ≫ cE) ∧
          GeometricallyIntegral (pullback.fst B.hom U.ι ≫ cE) ∧
          let _ : Algebra E K := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E K cE (pullback.fst B.hom U.ι)) := by
  intro hUNonempty hUIntegral
  let b := Spec.algebraMap k K
  let Cbar := pullback b c
  let cbar := pullback.fst b c
  let p := pullback.snd b c
  let : IsIntegral Cbar := GeometricallyIntegral.geometrically_isIntegral (f := c) b p cbar
    (IsPullback.of_hasPullback b c).flip
  let : Algebra K Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cbar
  let W := p ⁻¹ᵁ U
  have hW : (W : Set Cbar).Nonempty := by
    obtain ⟨x, hx⟩ := hU
    obtain ⟨y, hy⟩ := p.surjective x
    exact ⟨y, show p y ∈ U from hy.symm ▸ hx⟩
  let : Nonempty W := hW.to_subtype
  let : IsIntegral W := isIntegral_of_isOpenImmersion W.ι
  have hb : IsAffineHom b := inferInstanceAs (IsAffineHom (Spec.algebraMap k K))
  let : IsAffineHom p := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback b c) hb
  let : IsAffine W := (show IsAffineOpen U from inferInstanceAs (IsAffine (U : Scheme))).preimage p
  let jbar := coefficientModelMap b c U.ι
  have hRange : Set.range jbar = Set.range W.ι := by
    let square := coefficientBaseChange_isPullback b c U.ι
    have he : square.isoPullback.hom ≫ pullback.fst p U.ι = jbar := square.isoPullback_hom_fst
    rw [← he]
    change Set.range ((pullback.fst p U.ι) ∘ square.isoPullback.hom) = _
    have hSurj : Function.Surjective square.isoPullback.hom :=
      square.isoPullback.hom.homeomorph.surjective
    rw [Set.range_comp, Set.range_eq_univ.mpr hSurj,
      Set.image_univ, Scheme.Pullback.range_fst, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    rfl
  have hPlaces : M.openBoundaryPlaces jbar = M.openBoundaryPlaces W.ι := by
    ext w
    change (M.placeEquiv.symm w).val ∉ Set.range jbar ↔
      (M.placeEquiv.symm w).val ∉ Set.range W.ι
    rw [hRange]
  have hCard : Nat.card (GeometricBoundaryPoint k K c U.ι) =
      Nat.card (M.openBoundaryPlaces W.ι) := by
    rw [← hPlaces]
    exact Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k K c U.ι)
  have hGenus : geometricGenus k c = genusFF K Cbar.functionField :=
    geometricGenus_eq_genusFF_coefficientPullback k K c
  let : IsOpenImmersion (show (W : Scheme) ⟶ M.C from W.ι) :=
    inferInstanceAs (IsOpenImmersion W.ι)
  have hBound : (M.openBoundaryPlaces W.ι).Nonempty := by
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp
      (GeometricFundamentalGroup.openBoundary_card_pos_of_isAffine M W.ι)).1
    exact ⟨w.val, w.property⟩
  have hLower : Nat.card (M.openBoundaryPlaces W.ι) ≤ 2 := hCard ▸ hsmall
  have hHyperBar : 0 < 2 * (genusFF K Cbar.functionField : ℤ) - 2 +
      (Nat.card (M.openBoundaryPlaces W.ι) : ℤ) := by
    simpa only [hGenus, hCard] using hhyper
  let Ω := SeparableClosure (W : Scheme).functionField
  let w := (W : Scheme).genericExtensionMorphism Ω
  let x := w ≫ W.ι
  let z := w ≫ (p ∣_ U)
  have hProj : x ≫ p = z ≫ U.ι := by
    change (w ≫ W.ι) ≫ p = (w ≫ (p ∣_ U)) ≫ U.ι
    rw [Category.assoc, Category.assoc, morphismRestrict_ι]
  obtain ⟨B, hB, hIntegral, hP⟩ :=
    exists_normal_open_cover_three_boundary_of_small_boundary_of_perfectField
      k K c U hU x z hProj hBound hLower hHyperBar
  exact ⟨Ω, inferInstance, inferInstance, z, B, hB, hIntegral, hP⟩

/-- Boundary growth for the existing number-field reconstruction API. -/
alias exists_numberField_threeStep_sourceGrowthCover :=
  exists_threeStep_sourceGrowthCover_of_charZero

end AnabelianGeometry.ArithmeticIsomorphisms
