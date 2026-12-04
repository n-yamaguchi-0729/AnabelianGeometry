/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GrownCoverCompactification
public import Nyll.AnabelianGeometry.FiniteField.Inertia.NormalCoverBoundary
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.NormalDomination
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Cofinal pointed covers with three geometric boundary points

Every actual pointed Galois cover of an affine hyperbolic curve is dominated
by a pointed Galois cover with at least three omitted points on its own
full-constant geometric component. Small original boundaries are enlarged
by a proper abelian geometric cover, followed by arithmetic descent and
normal domination. Taking the common pointed Galois refinement preserves
the chosen original point, and its canonical compactification retains the
full-constant structure and native generic map even when ramified at infinity.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open AlgebraicGeometry.SmoothProperCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.FiniteField

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Pointed Galois covers with at least three boundary points over their
actual full constants are cofinal among all pointed Galois covers of an
affine hyperbolic curve. The actual covering schemes, specified point,
canonical normalization and generic coefficient maps are retained. -/
theorem exists_pointed_galois_cover_three_boundary_domination_of_perfectField
    (k κ : Type) [Field k] [PerfectField k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (U : C.Opens) [IsAffine U]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (A : FiniteEtale U)
    [let _ : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
     let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
     CategoryTheory.PreGaloisCategory.IsGalois A]
    (a : (fiber x).obj A)
    (hhyper : 0 < 2 * (geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c U.ι) : ℤ)) :
    let _ : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
    let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    let _ : SmoothOfRelativeDimension 1 (U.ι ≫ c) :=
      smoothOfRelativeDimension_comp 0 1 U.ι c
    let _ : Smooth (U.ι ≫ c) := SmoothOfRelativeDimension.smooth 1 (U.ι ≫ c)
    let _ : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (U.ι ≫ c)
    let _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
    ∃ (D : FiniteEtale U) (hDGalois : IsGalois D),
      let _ : IsGalois D := hDGalois
      ∃ (z : (fiber x).obj D) (t : D ⟶ A),
      (fiber x).map t z = a ∧
      ∃ (hDIntegral : IsIntegral D.left),
        let _ : IsIntegral D.left := hDIntegral
        let cD : D.left ⟶ Spec (.of k) := D.hom ≫ U.ι ≫ c
        let _ : Algebra k D.left.functionField := (baseToFunctionField cD).toAlgebra
        let E := algebraicClosure k D.left.functionField
        let q := connectedCoverGenericComposite D ≫ U.ι
        let i := connectedCoverCompactificationInclusion U.ι D
        Module.Finite k E ∧ ∃ (cE : q.normalization ⟶ Spec (.of E)) (σ : E →ₐ[k] κ),
          cE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = q.fromNormalization ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          SmoothOfRelativeDimension 1 (i ≫ cE) ∧ GeometricallyIntegral (i ≫ cE) ∧
          (i ≫ cE) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = cD ∧
          q.toNormalization ≫ cE =
            Spec.map (CommRingCat.ofHom (algebraMap E D.left.functionField)) ∧
          let _ : Algebra E κ := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E κ cE i) := by
  intro hUne hUint hUsmoothOne hUsmooth hUnormal hCnoeth
  classical
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral c
  let : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
  let M := CurveModel.ofSmoothProperCurve c
  have : IsOpenImmersion (show (U : Scheme) ⟶ M.C from U.ι) :=
    inferInstanceAs (IsOpenImmersion U.ι)
  have : QuasiCompact (show (U : Scheme) ⟶ M.C from U.ι) :=
    inferInstanceAs (QuasiCompact U.ι)
  have : QuasiSeparated (show (U : Scheme) ⟶ M.C from U.ι) :=
    inferInstanceAs (QuasiSeparated U.ι)
  by_cases hthree : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c U.ι)
  · have : IsFiniteEtale (𝟙 (U : Scheme)) := {}
    let P : FiniteEtale U := FiniteEtale.mk (𝟙 (U : Scheme))
    have : ConnectedSpace P.left := inferInstanceAs (ConnectedSpace U)
    have : IsConnected P := isConnected_of_connectedSpace_left P
    let u : A ⟶ P := MorphismProperty.Over.homMk A.hom (Category.comp_id A.hom)
    have : IsOpenImmersion (show P.left ⟶ C from U.ι) :=
      inferInstanceAs (IsOpenImmersion U.ι)
    have : IsFinite (show C ⟶ M.C from 𝟙 C) :=
      inferInstanceAs (IsFinite (𝟙 C))
    have hid : U.ι ≫ 𝟙 C = P.hom ≫ U.ι :=
      (Category.comp_id U.ι).trans (Category.id_comp U.ι).symm
    have hc : c ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = (𝟙 C) ≫ M.toBase := by
      change c ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = (𝟙 C) ≫ c
      simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id,
        Category.comp_id, Category.id_comp]
    obtain ⟨I, _, _, _, hbaseP, hpP, hsP, hgP, hboundaryP⟩ :=
      exists_fullConstant_compactification_transport k κ M U.ι P (𝟙 C) U.ι hid c hc
    have : IsProper (I.hom ≫ c) := hpP
    have : SmoothOfRelativeDimension 1 (I.hom ≫ c) := hsP
    have : GeometricallyIntegral (I.hom ≫ c) := hgP
    have hAI : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let cA : A.left ⟶ Spec (.of k) := A.hom ≫ U.ι ≫ c
    let : Algebra k A.left.functionField := (baseToFunctionField cA).toAlgebra
    obtain ⟨hE, cE, _, σ, hbase, hp, hs, hg, hos, hog, hobe, hgen, _, _, hb⟩ :=
      exists_fullConstants_open_cover_boundary_domination_of_perfectField
        k κ M U.ι P A (I.hom ≫ c) hbaseP u
    refine ⟨A, inferInstance, a, 𝟙 A, ?_, hAI,
      hE, cE, σ, hbase, hp, hs, hg, hos, hog, hobe, hgen, ?_⟩
    · simp only [CategoryTheory.Functor.map_id, FintypeCat.id_apply]
    · exact (hboundaryP.symm ▸ hthree).trans hb
  · let b := Spec.algebraMap k κ
    let Cκ := Limits.pullback b c
    let cκ := Limits.pullback.fst b c
    let pr := Limits.pullback.snd b c
    have : IsIntegral Cκ :=
      GeometricallyIntegral.geometrically_isIntegral (f := c) b pr cκ
        (CategoryTheory.IsPullback.of_hasPullback b c).flip
    let : Algebra κ Cκ.functionField := (baseToFunctionField cκ).toAlgebra
    let Mκ := CurveModel.ofSmoothProperCurve cκ
    let W := pr ⁻¹ᵁ U
    have hU : (U : Set C).Nonempty := by
      obtain ⟨u⟩ := ‹Nonempty U›
      exact ⟨u.val, u.property⟩
    have hW : (W : Set Cκ).Nonempty := by
      obtain ⟨u, hu⟩ := hU
      obtain ⟨w, hw⟩ := pr.surjective u
      refine ⟨w, ?_⟩
      change pr w ∈ U
      rw [hw]
      exact hu
    have : Nonempty W := hW.to_subtype
    have : IsIntegral W := isIntegral_of_isOpenImmersion W.ι
    have : IsAffineHom b := by
      dsimp only [b]
      infer_instance
    have : IsAffineHom pr :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
        (self := isAffineHom_isStableUnderBaseChange)
        (IsPullback.of_hasPullback b c) (inferInstance : IsAffineHom b)
    have : IsAffine W :=
      (show IsAffineOpen U from (inferInstance : IsAffine (U : Scheme))).preimage pr
    have : IsOpenImmersion (show (W : Scheme) ⟶ Mκ.C from W.ι) :=
      inferInstanceAs (IsOpenImmersion W.ι)
    let jκ := coefficientModelMap b c U.ι
    have hrange : Set.range jκ = Set.range W.ι := by
      let sq := coefficientBaseChange_isPullback b c U.ι
      have hv : sq.isoPullback.hom ≫ Limits.pullback.fst pr U.ι = jκ :=
        sq.isoPullback_hom_fst
      rw [← hv]
      change Set.range ((Limits.pullback.fst pr U.ι) ∘ sq.isoPullback.hom) = _
      have hsurj : Function.Surjective sq.isoPullback.hom :=
        sq.isoPullback.hom.homeomorph.surjective
      rw [Set.range_comp, Set.range_eq_univ.mpr hsurj,
        Set.image_univ, Scheme.Pullback.range_fst, Scheme.Opens.range_ι,
        Scheme.Opens.range_ι]
      rfl
    have hplaces : Mκ.openBoundaryPlaces jκ = Mκ.openBoundaryPlaces W.ι := by
      ext w
      change (Mκ.placeEquiv.symm w).val ∉ Set.range jκ ↔
        (Mκ.placeEquiv.symm w).val ∉ Set.range W.ι
      rw [hrange]
    have hr : Nat.card (GeometricBoundaryPoint k κ c U.ι) =
        Nat.card (Mκ.openBoundaryPlaces W.ι) := by
      rw [← hplaces]
      exact Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k κ c U.ι)
    have hg : geometricGenus k c = genusFF κ Cκ.functionField :=
      geometricGenus_eq_genusFF_coefficientPullback k κ c
    have hsmall : Nat.card (Mκ.openBoundaryPlaces W.ι) ≤ 2 := by omega
    have hhyperκ : 0 < 2 * (genusFF κ Cκ.functionField : ℤ) - 2 +
        (Nat.card (Mκ.openBoundaryPlaces W.ι) : ℤ) := by
      simpa only [hg, hr] using hhyper
    have hbound : (Mκ.openBoundaryPlaces W.ι).Nonempty := by
      obtain ⟨w⟩ := (Nat.card_pos_iff.mp
        (GeometricFundamentalGroup.openBoundary_card_pos_of_isAffine Mκ W.ι)).1
      exact ⟨w.val, w.property⟩
    let Ω₀ := SeparableClosure (W : Scheme).functionField
    let y := (W : Scheme).genericExtensionMorphism Ω₀
    let xi := y ≫ W.ι
    let x₀ := y ≫ (pr ∣_ U)
    have hxi : xi ≫ pr = x₀ ≫ U.ι := by
      change (y ≫ W.ι) ≫ pr = (y ≫ (pr ∣_ U)) ≫ U.ι
      rw [Category.assoc, Category.assoc, morphismRestrict_ι]
    obtain ⟨B, hB, hBI, hP, yP, _, _, _, hL, cL, σL,
      hbaseL, hpL, hsL, hgL, _, _, _, hboundaryL⟩ :=
      exists_normal_open_cover_three_boundary_of_small_boundary_of_perfectField
        k κ c U hU xi x₀ hxi hbound hsmall hhyperκ
    have : IsGalois B := hB
    have : IsIntegral B.left := hBI
    let P := (FiniteEtale.pullback U.ι).obj B
    have : IsGalois P := hP
    let cB : B.left ⟶ Spec (.of k) := B.hom ≫ c
    let : Algebra k B.left.functionField := (baseToFunctionField cB).toAlgebra
    let L := algebraicClosure k B.left.functionField
    have : Module.Finite k L := hL
    let : Algebra L κ := σL.toRingHom.toAlgebra
    have : IsScalarTower k L κ := IsScalarTower.of_algHom σL
    have : IsProper cL := hpL
    have : SmoothOfRelativeDimension 1 cL := hsL
    have : GeometricallyIntegral cL := hgL
    have : Smooth cB := by infer_instance
    have : IsNormalIntegral B.left := Smooth.isNormalIntegral_of_isIntegral cB
    have : IsFinite (show B.left ⟶ M.C from B.hom) := B.prop.toIsFinite
    let jP : P.left ⟶ B.left := Limits.pullback.fst B.hom U.ι
    have : IsOpenImmersion jP :=
      inferInstanceAs (IsOpenImmersion (Limits.pullback.fst B.hom U.ι))
    have hjP : jP ≫ B.hom = P.hom ≫ U.ι := Limits.pullback.condition
    obtain ⟨I, _, _, _, hbaseP, hpP, hsP, hgP, hboundaryP⟩ :=
      exists_fullConstant_compactification_transport (Y := B.left)
        L κ M U.ι P B.hom jP hjP cL hbaseL
    have : IsProper (I.hom ≫ cL) := hpP
    have : SmoothOfRelativeDimension 1 (I.hom ≫ cL) := hsP
    have : GeometricallyIntegral (I.hom ≫ cL) := hgP
    obtain ⟨s⟩ := nonempty_fiber_iso x₀ x
    let yPx := s.hom.app P yP
    obtain ⟨D, hD, z, u, t, _, ht, _⟩ :=
      exists_pointed_common_galois_domination (fiber x) P A yPx a
    have : IsGalois D := hD
    have hDI : IsIntegral D.left := isIntegral_left_of_isConnected_finiteEtale D
    let cD : D.left ⟶ Spec (.of k) := D.hom ≫ U.ι ≫ c
    let : Algebra k D.left.functionField := (baseToFunctionField cD).toAlgebra
    obtain ⟨hE, cE, _, σ, hbase, hp, hs, hgeom, hos, hog, hobe, hgen, _, _, hb⟩ :=
      exists_fullConstants_open_cover_boundary_domination_of_perfectField
        L κ M U.ι P D (I.hom ≫ cL) hbaseP u
    refine ⟨D, hD, z, t, ht, hDI,
      hE, cE, σ, hbase, hp, hs, hgeom, hos, hog, hobe, hgen, ?_⟩
    have hboundaryL' : 3 ≤ Nat.card (GeometricBoundaryPoint L κ cL jP) := hboundaryL
    exact (hboundaryL'.trans (le_of_eq hboundaryP.symm)).trans hb

/-- The finite-field form, with finite full constants. -/
theorem exists_pointed_galois_cover_three_boundary_domination
    (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (U : C.Opens) [IsAffine U]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (A : FiniteEtale U)
    [let _ : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
     let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
     CategoryTheory.PreGaloisCategory.IsGalois A]
    (a : (fiber x).obj A)
    (hhyper : 0 < 2 * (geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c U.ι) : ℤ)) :
    let _ : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
    let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    let _ : SmoothOfRelativeDimension 1 (U.ι ≫ c) :=
      smoothOfRelativeDimension_comp 0 1 U.ι c
    let _ : Smooth (U.ι ≫ c) := SmoothOfRelativeDimension.smooth 1 (U.ι ≫ c)
    let _ : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (U.ι ≫ c)
    let _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
    ∃ (D : FiniteEtale U) (hDGalois : IsGalois D),
      let _ : IsGalois D := hDGalois
      ∃ (z : (fiber x).obj D) (t : D ⟶ A),
      (fiber x).map t z = a ∧
      ∃ (hDIntegral : IsIntegral D.left),
        let _ : IsIntegral D.left := hDIntegral
        let cD : D.left ⟶ Spec (.of k) := D.hom ≫ U.ι ≫ c
        let _ : Algebra k D.left.functionField := (baseToFunctionField cD).toAlgebra
        let E := algebraicClosure k D.left.functionField
        let q := connectedCoverGenericComposite D ≫ U.ι
        let i := connectedCoverCompactificationInclusion U.ι D
        Finite E ∧ ∃ (cE : q.normalization ⟶ Spec (.of E)) (σ : E →ₐ[k] κ),
          cE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = q.fromNormalization ≫ c ∧
          IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
          SmoothOfRelativeDimension 1 (i ≫ cE) ∧ GeometricallyIntegral (i ≫ cE) ∧
          (i ≫ cE) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = cD ∧
          q.toNormalization ≫ cE =
            Spec.map (CommRingCat.ofHom (algebraMap E D.left.functionField)) ∧
          let _ : Algebra E κ := σ.toRingHom.toAlgebra
          3 ≤ Nat.card (GeometricBoundaryPoint E κ cE i) := by
  intro hUne hUint hUsmoothOne hUsmooth hUnormal hCnoeth
  obtain ⟨D, hD, z, t, ht, hInt, hE, cE, σ, hbase, hp, hs, hg, hos, hog, hobe, hgen, hb⟩ :=
    exists_pointed_galois_cover_three_boundary_domination_of_perfectField k κ c U x A a hhyper
  let : IsGalois D := hD
  let : IsIntegral D.left := hInt
  let cD : D.left ⟶ Spec (.of k) := D.hom ≫ U.ι ≫ c
  let : Algebra k D.left.functionField := (baseToFunctionField cD).toAlgebra
  let : Module.Finite k (algebraicClosure k D.left.functionField) := hE
  exact ⟨D, hD, z, t, ht, hInt, Module.finite_of_finite k,
    cE, σ, hbase, hp, hs, hg, hos, hog, hobe, hgen, hb⟩

end AnabelianGeometry.FiniteField
