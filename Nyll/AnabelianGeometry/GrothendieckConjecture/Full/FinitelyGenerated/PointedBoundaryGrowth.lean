/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepSourceGrowth
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.SchemeTheory.FunctionFields.GeometricallyConnectedOpen
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Boundary growth at a prescribed point of an arbitrary open immersion -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AnabelianGeometry.FiniteField EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Grow the boundary on the geometric proper model and restrict the descended normal
cover along the given open immersion. Its subgroup is taken at the specified arithmetic
point and its three punctures are counted over the full constant field of the cover. -/
theorem exists_pointed_threeStep_growthCover
    (k K : Type) [Field k] [CharZero k] [Field K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C X : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) (j ≫ c))
    (hpos : 0 < Nat.card (GeometricBoundaryPoint k K c j))
    (hsmall : Nat.card (GeometricBoundaryPoint k K c j) ≤ 2)
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ)) :
    let z := x ≫ pullback.snd (Spec.algebraMap k K) (j ≫ c)
    let p := arithmeticFundamentalGroupHom k K (j ≫ c) z
    ∃ (B : FiniteEtale C) (hB : IsIntegral B.left),
      let _ : IsIntegral B.left := hB
      let P := (FiniteEtale.pullback j).obj B
      IsGalois P ∧
      ∃ (w : (fiber z).obj P) (H : OpenNormalSubgroup (ArithmeticThreeStepQuotient p.ker)),
        H.toSubgroup.comap (arithmeticThreeStepMk p.ker).toMonoidHom =
          MulAction.stabilizer π₁ᵉᵗ(z) w ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection p).ker ≤ H.toSubgroup ∧
        let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
        let _ : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
        let E := algebraicClosure k B.left.functionField
        Module.Finite k E ∧ ∃ (cE : B.left ⟶ Spec (.of E)) (σ : E →ₐ[k] K),
          cE ≫ Spec.algebraMap k E = B.hom ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          GeometricallyIntegral (pullback.fst B.hom j ≫ cE) ∧
          let _ : Algebra E K := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E K cE (pullback.fst B.hom j)) := by
  intro z p
  let b := Spec.algebraMap k K
  let Cbar := pullback b c
  let cbar := pullback.fst b c
  let pr := pullback.snd b c
  let : IsIntegral Cbar := GeometricallyIntegral.geometrically_isIntegral (f := c) b pr cbar
    (IsPullback.of_hasPullback b c).flip
  let : Algebra K Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cbar
  let U : C.Opens := ⟨Set.range j, j.isOpenEmbedding.isOpen_range⟩
  let V := pr ⁻¹ᵁ U
  have hU : (U : Set C).Nonempty := Set.range_nonempty j
  have hV : (V : Set Cbar).Nonempty := by
    obtain ⟨a, ha⟩ := hU
    obtain ⟨v, hv⟩ := pr.surjective a
    exact ⟨v, show pr v ∈ U from hv.symm ▸ ha⟩
  let jbar := coefficientModelMap b c j
  have hRange : Set.range jbar = Set.range V.ι := by
    let square := coefficientBaseChange_isPullback b c j
    simpa only [Set.preimage_univ, Set.image_univ, Scheme.Opens.range_ι] using!
      (Scheme.image_preimage_eq_of_isPullback square.flip Set.univ)
  have hPlaces : M.openBoundaryPlaces jbar = M.openBoundaryPlaces V.ι := by
    ext w
    change (M.placeEquiv.symm w).val ∉ Set.range jbar ↔
      (M.placeEquiv.symm w).val ∉ Set.range V.ι
    rw [hRange]
  have hCard : Nat.card (GeometricBoundaryPoint k K c j) =
      Nat.card (M.openBoundaryPlaces V.ι) := by
    rw [← hPlaces]
    exact Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k K c j)
  have hGenus : SmoothProperCurve.geometricGenus k c = genusFF K Cbar.functionField :=
    geometricGenus_eq_genusFF_coefficientPullback k K c
  have hBoundary : (M.openBoundaryPlaces V.ι).Nonempty := by
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp (hCard ▸ hpos :
      0 < Nat.card (M.openBoundaryPlaces V.ι))).1
    exact ⟨w.val, w.property⟩
  have hHyperBar : 0 < 2 * (genusFF K Cbar.functionField : ℤ) - 2 +
      (Nat.card (M.openBoundaryPlaces V.ι) : ℤ) := by
    simpa only [hGenus, hCard] using hHyper
  obtain ⟨F, hF, algF, N, d, hd, het, hGal, hab, _, hcount, _⟩ :=
    GeometricFundamentalGroup.exists_abelian_cover_three_boundary_of_small_boundary
      M V hV hBoundary (hCard ▸ hsmall) hHyperBar
  let dC : N.C ⟶ Cbar := d
  let : IsFiniteEtale dC := het
  let : IsGalois (FiniteEtale.mk dC) := hGal
  let : IsMulCommutative (Aut (FiniteEtale.mk dC)) := hab
  let xbar := x ≫ jbar
  have hxbar : xbar ≫ pr = z ≫ j := by
    change (x ≫ jbar) ≫ pr = (x ≫ pullback.snd b (j ≫ c)) ≫ j
    rw [Category.assoc, Category.assoc, (coefficientBaseChange_isPullback b c j).w]
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected (fiber xbar) (FiniteEtale.mk dC)
  change 3 ≤ Nat.card (N.openBoundaryPlaces ((dC ≫ pr) ⁻¹ᵁ U).ι) at hcount
  have hCover := exists_normal_cover_three_boundary_of_abelian_geometric_model_of_perfectField
    k K c U hU xbar N dC hd a hcount
  rw [hxbar] at hCover
  obtain ⟨B, hB, y, hFirst, _, hInt, hE, cE, σ,
    hbase, hproper, hsmooth, hgeom, _, hboundary⟩ := hCover
  let : IsGalois B := hB
  let : IsDominant j := ⟨j.denseRange_of_isOpenImmersion⟩
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  let : QuasiCompact j := quasiCompact_of_compactSpace j
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral c
  obtain ⟨hP, w, _, H, hH, hHfirst⟩ :=
    exists_threeStep_image_of_firstKernel_cover_restriction k K j c z B y hFirst
  refine ⟨B, hInt, ?_⟩
  intro integralB P
  let : IsGalois P := hP
  let : Nonempty (pullback B.hom j : Scheme) :=
    (connectedSpace_left_of_isConnected P).toNonempty
  let : Surjective (pullback.fst B.hom j ≫ cE) :=
    ⟨Function.surjective_to_subsingleton _⟩
  let : GeometricallyIntegral cE := hgeom
  have hopen : GeometricallyIntegral (pullback.fst B.hom j ≫ cE) :=
    GeometricallyIntegral.comp_of_isOpenImmersion (pullback.fst B.hom j) cE
  refine ⟨hP, w, H, hH, hHfirst, ?_⟩
  intro cB algB E
  refine ⟨hE, cE, σ, hbase, hproper, hsmooth, hgeom, hopen, ?_⟩
  simpa only [GeometricBoundaryPoint, Scheme.Pullback.range_fst, Scheme.Opens.range_ι,
    Scheme.Hom.coe_preimage] using! hboundary

end AnabelianGeometry.ArithmeticIsomorphisms
