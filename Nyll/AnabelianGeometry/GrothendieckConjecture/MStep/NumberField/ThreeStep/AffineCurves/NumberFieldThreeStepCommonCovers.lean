/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.AlignedFiniteCoverMarkings
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepMatchedAlignedMixed
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.FinitelyGeneratedMixedPuncturedCurveReconstruction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.AlignedCoverGeometricMonodromy
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepMatchedAbelianActions
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepGeometricDescent
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.AffineGeometricCurveNumerics
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Three-step reconstruction from the matched normal covering curves -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

attribute [local instance] threeStepOpenSubgroupTopologicalGroup
  threeStepOpenSubgroupCompact threeStepKernelCompact

variable
    (k E K : Type) [Field k] [CharZero k] [Field E] [CharZero E] [Field.FG E]
    [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K] [_root_.IsGalois k K]
    [IsFiniteEtale (Spec.algebraMap k E)]

variable
    {C D X Y CA CB : Scheme} [IsIntegral C] [IsIntegral CA]
    [IsIntegral X] [IsIntegral Y] [IsNormalIntegral X] [IsNormalIntegral Y]
    [IsAffine X] [IsAffine Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]

variable
    (A : FiniteEtale X) (B : FiniteEtale Y) [IsGalois A] [IsGalois B]
    [IsIntegral A.left] [IsIntegral B.left] [IsAffine A.left] [IsAffine B.left]
    (cA : CA ⟶ Spec (.of E)) (cB : CB ⟶ Spec (.of E))
    [IsProper cA] [IsProper cB]
    [SmoothOfRelativeDimension 1 cA] [SmoothOfRelativeDimension 1 cB]
    [GeometricallyIntegral cA] [GeometricallyIntegral cB]
    (jA : A.left ⟶ CA) (jB : B.left ⟶ CB) [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hA : A.hom ≫ j ≫ c = (jA ≫ cA) ≫ Spec.algebraMap k E)
    (hB : B.hom ≫ i ≫ d = (jB ≫ cB) ≫ Spec.algebraMap k E)
    (hHyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ))
    (hThree : 3 ≤ Nat.card (GeometricBoundaryPoint E K cA jA))

local notation "b" => Spec.algebraMap k K
local notation "e" => Spec.algebraMap E K
local notation "f" => j ≫ c
local notation "g" => i ≫ d
local notation "fA" => jA ≫ cA
local notation "gB" => jB ≫ cB

include hA hB hHyper hThree in
/-- Actual matched normal covers over their common full constants allow
the three-step reconstruction to be performed on the covers and descended
to the original curves, retaining the entire geometric abelian action. -/
theorem exists_finitelyGeneratedIso_of_threeStep_matchedNormalCovers :
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    let UA := (pullback e fA : Scheme)
    let VB := (pullback e gB : Scheme)
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hIntV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let hIntUA : IsIntegral UA := originalGeometricOpen_isIntegral E K cA jA
    let hIntVB : IsIntegral VB := originalGeometricOpen_isIntegral E K cB jB
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let MA := tameGenericMarking E K fA
    let NB := tameGenericMarking E K gB
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let ΩA := SeparableClosure A.left.functionField
    let ΛB := SeparableClosure B.left.functionField
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
    let _ : IrreducibleSpace UA := @irreducibleSpace_of_isIntegral UA hIntUA
    let _ : IrreducibleSpace VB := @irreducibleSpace_of_isIntegral VB hIntVB
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let _ : Algebra UA.functionField ΩA := MA.fieldAlgebra
    let _ : Algebra VB.functionField ΛB := NB.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let xA := UA.genericExtensionMorphism ΩA
    let yB := VB.genericExtensionMorphism ΛB
    let x₀ := x ≫ pullback.snd b f
    let y₀ := y ≫ pullback.snd b g
    let _a₀ := xA ≫ pullback.snd e fA
    let _b₀ := yB ≫ pullback.snd e gB
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q := arithmeticFundamentalGroupHom k K g y₀
    ∀ (Φ : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker)
      (hΦ : ∀ z, arithmeticThreeStepProjection q (Φ z) = arithmeticThreeStepProjection p z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient p.ker)) [H.toSubgroup.Normal]
      (_hFirst : arithmeticFirstKernel (arithmeticThreeStepProjection p).ker ≤ H.toSubgroup)
      (w : (fiber x₀).obj A) (v : (fiber y₀).obj B),
    MulAction.stabilizer π₁ᵉᵗ(x₀) w = (threeStepCoverPreimage p H).toSubgroup →
    MulAction.stabilizer π₁ᵉᵗ(y₀) v =
      (threeStepCoverPreimage q (transportThreeStepCover p q Φ H)).toSubgroup →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    ∃ (J : X ≅ Y) (hJ : J.hom ≫ g = f),
      let Jbar := coefficientBaseChangeSchemeIso b f g J hJ
      ∃ t : fiber (x ≫ Jbar.hom) ≅ fiber y,
        ∀ z, geometricAbelianMap x y Jbar.hom t z =
          geometricAbelianEquivOfMixed k K f g x y sigma (mixedEquivOfThreeStep sigma p q Φ hΦ)
            (mixedEquivOfThreeStep_over_base sigma p q Φ hΦ) z := by
  intro U V UA VB hU hV hUA hVB M N MA NB Ω Λ ΩA ΛB
    hIrrU hIrrV hIrrUA hIrrVB hΩ hΛ hΩA hΛB x y xA yB x₀ y₀ a₀ b₀ p q
    Φ hΦ H hNormal hFirst w v hw hv sigma hPrimes
  let : IsFiniteEtale A.hom := A.prop
  let : IsFiniteEtale B.hom := B.prop
  let : Surjective A.hom := IsFiniteEtale.surjective (show A.left ⟶ X from A.hom)
  let : Surjective B.hom := IsFiniteEtale.surjective (show B.left ⟶ Y from B.hom)
  let : IsNormalIntegral A.left := isNormalIntegral_left_of_isConnected_finiteEtale A
  let : IsNormalIntegral B.left := isNormalIntegral_left_of_isConnected_finiteEtale B
  let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 j c
  let : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 i d
  let : Smooth (pullback.fst b f) := MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback b f).flip (SmoothOfRelativeDimension.smooth 1 f)
  let : Smooth (pullback.fst b g) := MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback b g).flip (SmoothOfRelativeDimension.smooth 1 g)
  let : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (pullback.fst b f)
  let : IsNormalIntegral V := Smooth.isNormalIntegral_of_isIntegral (pullback.fst b g)
  obtain ⟨u, hu, s, t, huSq, huK, hpA, huGeom⟩ :=
    exists_alignedFiniteCover_paths_at_projectedPoints k E K f fA A.hom hA M MA
      x₀ a₀ M.overOriginal MA.overOriginal
  obtain ⟨v', hv', s', t', hvSq, hvK, hqB, hvGeom⟩ :=
    exists_alignedFiniteCover_paths_at_projectedPoints k E K g gB B.hom hB N NB
      y₀ b₀ N.overOriginal NB.overOriginal
  obtain ⟨Ψ, hΨ, hRep, hLift⟩ :=
    exists_mixed_of_threeStep_of_alignedNormalCover k E K f g A B fA gB
      x₀ y₀ a₀ b₀ s s' w v sigma hpA hqB Φ hΦ H hFirst hw hv
  let : GeometricallyConnected cA := GeometricallyIrreducible.geometricallyConnected cA
  let : GeometricallyConnected cB := GeometricallyIrreducible.geometricallyConnected cB
  have hCardA := geometricBoundaryPoint_card_eq_literalComplement E K cA jA
  obtain ⟨I, ⟨hI, tI, hIAb⟩, _⟩ :=
    finitelyGeneratedMixedCurveReconstruction_of_isSepClosure E K cA cB jA jB
      (hCardA ▸ hThree) sigma hPrimes Ψ hΨ
  let Ibar := coefficientBaseChangeSchemeIso e fA gB I hI
  let i₁ := (continuousConjAut s).toMulEquiv.toMonoidHom.comp
    (fundamentalGroupHom A.hom a₀).toMonoidHom
  let i₂ := (continuousConjAut s').toMulEquiv.toMonoidHom.comp
    (fundamentalGroupHom B.hom b₀).toMonoidHom
  let m₁ := (arithmeticThreeStepMk p.ker).toMonoidHom
  let m₂ := Φ.symm.toMulEquiv.toMonoidHom.comp (arithmeticThreeStepMk q.ker).toMonoidHom
  let G := (arithmeticThreeStepProjection p).toMonoidHom
  let H₂ := transportThreeStepCover p q Φ H
  let : H₂.toSubgroup.Normal := transportThreeStepCover_normal p q Φ H
  let H₁₀ := (threeStepCoverPreimage p H).toSubgroup
  let H₂₀ := (threeStepCoverPreimage q H₂).toSubgroup
  let : H₁₀.Normal := threeStepCoverPreimage_normal p H
  let : H₂₀.Normal := threeStepCoverPreimage_normal q H₂
  obtain ⟨e₁, he₁⟩ := exists_normalCoverGroupEquiv_of_fiberIso x₀ A w H₁₀ hw a₀ s
  obtain ⟨e₂, he₂⟩ := exists_normalCoverGroupEquiv_of_fiberIso y₀ B v H₂₀ hv b₀ s'
  have hRange₁ : i₁.range = H.toSubgroup.comap m₁ := by
    change i₁.range = H₁₀
    have hi₁ : i₁ = H₁₀.subtype.comp e₁.toMulEquiv.toMonoidHom :=
      MonoidHom.ext fun z => (he₁ z).symm
    rw [hi₁, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e₁.surjective, Subgroup.map_top,
      Subgroup.range_subtype]
  have hRange₂ : i₂.range = H.toSubgroup.comap m₂ := by
    change i₂.range = H₂₀
    have hi₂ : i₂ = H₂₀.subtype.comp e₂.toMulEquiv.toMonoidHom :=
      MonoidHom.ext fun z => (he₂ z).symm
    rw [hi₂, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e₂.surjective, Subgroup.map_top,
      Subgroup.range_subtype]
  have hp₂ (z : π₁ᵉᵗ(y₀)) : G (m₂ z) = q z := by
    change arithmeticThreeStepProjection p
      (Φ.symm (arithmeticThreeStepMk q.ker z)) = q z
    rw [← hΦ, Φ.apply_symm_apply, arithmeticThreeStepProjection_apply_mk]
  have huGeom' (z : π₁ᵉᵗ(xA)) :
      i₁ (fundamentalGroupHom (pullback.snd e fA) xA z) =
        fundamentalGroupHom (pullback.snd b f) x (t.conjAut (fundamentalGroupHom u xA z)) := by
    exact huGeom z
  have hvGeom' (z : π₁ᵉᵗ(yB)) :
      i₂ (fundamentalGroupHom (pullback.snd e gB) yB z) =
        fundamentalGroupHom (pullback.snd b g) y (t'.conjAut (fundamentalGroupHom v' yB z)) := by
    exact hvGeom z
  obtain ⟨a, ha, haLabel, haRange⟩ := exists_alignedCover_geometricQuotientLabels k E K f fA
    A.hom u x xA s t hpA huGeom' m₁ G
      (QuotientGroup.mk'_surjective (arithmeticThirdDerived p.ker)) (fun _ => rfl) H hRange₁
  obtain ⟨b', hb', hbLabel, hbRange⟩ := exists_alignedCover_geometricQuotientLabels k E K g gB
    B.hom v' y yB s' t' hqB hvGeom' m₂ G
      (Φ.symm.surjective.comp (QuotientGroup.mk'_surjective (arithmeticThirdDerived q.ker)))
      hp₂ H hRange₂
  obtain ⟨hGeoLift, hGeoRep, hComp⟩ := threeStep_matched_geometricCoverAbelianActions k E K
    f g fA gB x y xA yB u v' t t' sigma i₁ i₂ hpA hqB huGeom' hvGeom' Φ hΦ Ψ hΨ hRep hLift
  let W : FiniteEtale U := FiniteEtale.mk u
  let Z : FiniteEtale V := FiniteEtale.mk v'
  let S := H.toSubgroup.comap G.ker.subtype
  let : S.Normal := hNormal.comap G.ker.subtype
  have hRawA := pointedFundamentalGroupHom_range_eq_stabilizer (S := U) W xA (xA ≫ u) rfl
  have hRawB := pointedFundamentalGroupHom_range_eq_stabilizer (S := V) Z yB (yB ≫ v') rfl
  have hStabA := hRawA.symm.trans haRange
  have hStabB := hRawB.symm.trans hbRange
  let : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace UA)
  let : ConnectedSpace Z.left := inferInstanceAs (ConnectedSpace VB)
  let : IsConnected W := isConnected_of_connectedSpace_left W
  let : IsConnected Z := isConnected_of_connectedSpace_left Z
  let : IsGalois W := isGalois_of_stabilizer_normal (fiber (X := U) (xA ≫ u)) W _
    (hStabA ▸ (inferInstance : (S.comap a).Normal))
  let : IsGalois Z := isGalois_of_stabilizer_normal (fiber (X := V) (yB ≫ v')) Z _
    (hStabB ▸ (inferInstance : (S.comap b').Normal))
  let : Surjective W.hom := IsFiniteEtale.surjective u
  let : Surjective Z.hom := IsFiniteEtale.surjective v'
  have hLabel (z : π₁ᵉᵗ(xA)) (w' : π₁ᵉᵗ(yB)) :
      a (fundamentalGroupHom W.hom xA z) = b' (fundamentalGroupHom Z.hom yB w') ↔
        arithmeticThreeStepMk q.ker (i₂ (fundamentalGroupHom (pullback.snd e gB) yB w')) =
          Φ (arithmeticThreeStepMk p.ker
            (i₁ (fundamentalGroupHom (pullback.snd e fA) xA z))) := by
    change a (fundamentalGroupHom u xA z) = b' (fundamentalGroupHom v' yB w') ↔ _
    rw [← Subtype.val_inj, haLabel, hbLabel]
    change arithmeticThreeStepMk p.ker (fundamentalGroupHom (pullback.snd b f) x
        (t.conjAut (fundamentalGroupHom u xA z))) =
      Φ.symm (arithmeticThreeStepMk q.ker (fundamentalGroupHom (pullback.snd b g) y
        (t'.conjAut (fundamentalGroupHom v' yB w')))) ↔ _
    rw [← huGeom' z, ← hvGeom' w']
    exact ⟨fun h => (Φ.toMulEquiv.toEquiv.eq_symm_apply.mp h).symm,
      fun h => Φ.toMulEquiv.toEquiv.eq_symm_apply.mpr h.symm⟩
  have hIAb' : geometricAbelianMap xA yB Ibar.hom tI =
      ContinuousMonoidHom.ofClass
      (geometricAbelianEquivOfMixed E K fA gB xA yB sigma Ψ hΨ) :=
    DFunLike.ext _ _ hIAb
  let F := mixedEquivOfThreeStep sigma p q Φ hΦ
  let hF := mixedEquivOfThreeStep_over_base sigma p q Φ hΦ
  let F₀ := geometricAbelianEquivOfMixed k K f g x y sigma F hF
  let : IsMulTorsionFree (TopologicalAbelianization π₁ᵉᵗ(y)) :=
    isMulTorsionFree_geometricAbelianization_of_affine k K d i y
  have hHyperA : 0 < 2 * (SmoothProperCurve.geometricGenus E cA : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint E K cA jA) : ℤ) := by omega
  have hIbarK : Ibar.hom ≫ Z.hom ≫ pullback.fst b g = W.hom ≫ pullback.fst b f := by
    change Ibar.hom ≫ v' ≫ pullback.fst b g = u ≫ pullback.fst b f
    rw [hvK, huK, coefficientBaseChangeSchemeIso_fst]
  have hFaith (J L : W.left ≅ Z.left)
      (hJ : J.hom ≫ Z.hom ≫ pullback.fst b g = W.hom ≫ pullback.fst b f)
      (hL : L.hom ≫ Z.hom ≫ pullback.fst b g = W.hom ≫ pullback.fst b f) :
      ∀ (tJ : fiber (xA ≫ J.hom) ≅ fiber yB) (tL : fiber (xA ≫ L.hom) ≅ fiber yB),
        geometricAbelianMap xA yB J.hom tJ = geometricAbelianMap xA yB L.hom tL → J = L := by
    rw [show Z.hom ≫ pullback.fst b g = pullback.fst e gB from hvK,
      show W.hom ≫ pullback.fst b f = pullback.fst e fA from huK] at hJ hL
    let : IsSepClosure UA.functionField ΩA := MA.geometricClosure
    exact fun tJ tL h =>
      coefficientSchemeIso_eq_of_geometricAbelianAction_eq_of_affineHyperbolic
        cA jA (pullback.fst e gB) yB J L hJ hL tJ tL hHyperA h
  obtain ⟨J, hJ, tJ, hJAb⟩ := exists_originalAffineIso_of_matchedGeometricCoverAction
    k K c j g M N (ContinuousMonoidHom.ofClass F₀) hHyper
      (geometricAbelianEquivOfMixed_equivariant k K f g x y sigma F hF)
      W Z xA yB t t' Ibar hIbarK tI hFaith S a b' ha hb' hStabA hStabB
      (fun u' v'' h => DFunLike.congr_fun hIAb' _ |>.trans
        (hGeoRep u' v'' ((hLabel u' v'').mp h)))
      (fun u' => by
        obtain ⟨v'', hv''⟩ := hGeoLift u'
        exact ⟨v'', (hLabel u' v'').mpr hv''⟩)
      ((congrArg (fun h => (geometricAbelianMap yB y v' t').comp h) hIAb').trans hComp)
  exact ⟨J, hJ, tJ, fun z => DFunLike.congr_fun hJAb z⟩

/-- The number-field entry for the same construction. -/
alias exists_numberFieldIso_of_threeStep_matchedNormalCovers :=
  exists_finitelyGeneratedIso_of_threeStep_matchedNormalCovers

end AnabelianGeometry.ArithmeticIsomorphisms
