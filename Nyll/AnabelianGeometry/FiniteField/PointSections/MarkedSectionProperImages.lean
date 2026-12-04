/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.OpenH1PointCount
public import Nyll.EtaleFundamentalGroups.Cohomology.MarkedSectionCoverFrobenius
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SectionCoverConnected
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Rational points of marked section-cover compactifications

The mixed-quotient comparison preserves the intrinsic proper image inside
actual open H¹. Restriction gives an equivariant comparison of the original
compactifications, hence equality of their rational-point existence by the
curve trace formula. Only the actual compactifications and their open
inclusions are supplied; the geometric models and weight calculations are
constructed internally.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale EtaleCohomology.Classical ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma
open EtaleFundamentalGroups.Cohomology NeronModelInfra

namespace AnabelianGeometry.FiniteField

variable (k L : Type uGeom) [Field k] [Finite k] [Field L]
  [Algebra k L] [IsSepClosure k L]
  {X Y : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
  {ΩX ΩY : Type uGeom} [Field ΩX] [Field ΩY] [IsSepClosed ΩX] [IsSepClosed ΩY]
  [Algebra X.functionField ΩX] [IsSepClosure X.functionField ΩX]
  [Algebra Y.functionField ΩY] [IsSepClosure Y.functionField ΩY]
  [Algebra k ΩX] [Algebra L ΩX] [IsScalarTower k L ΩX]
  [Algebra k ΩY] [Algebra L ΩY] [IsScalarTower k L ΩY]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) fX)]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) fY)]
  (xiX : Spec (.of ΩX) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) fX)
  (xiY : Spec (.of ΩY) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) fY)

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))

/-- A marked Sigma mixed-quotient isomorphism preserves rational-point
existence on the actual compactifications of corresponding section covers. -/
theorem nonempty_markedSectionCover_compactificationPoints_iff
    (hXX : xiX ≫ Limits.pullback.snd b fX = X.genericExtensionMorphism ΩX)
    (hXL : xiX ≫ Limits.pullback.fst b fX =
      Spec.map (CommRingCat.ofHom (algebraMap L ΩX)))
    (hYX : xiY ≫ Limits.pullback.snd b fY = Y.genericExtensionMorphism ΩY)
    (hYL : xiY ≫ Limits.pullback.fst b fY =
      Spec.map (CommRingCat.ofHom (algebraMap L ΩY)))
    (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
    (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q) :
    let πX := arithmeticFundamentalGroupHom k L fX (xiX ≫ Limits.pullback.snd b fX)
    let πY := arithmeticFundamentalGroupHom k L fY (xiY ≫ Limits.pullback.snd b fY)
    let _compactKerX : CompactSpace πX.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πX
    let _compactKerY : CompactSpace πY.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πY
    ∀ (e : ArithmeticQuotient sigma πX.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πY.toMonoidHom.ker)
      (he : ∀ g, arithmeticProjection sigma πY (e g) = arithmeticProjection sigma πX g)
      (s : (L ≃ₐ[k] L) →* ArithmeticFirstQuotient πX.toMonoidHom.ker)
      (_hs : ∀ γ, arithmeticFirstProjection πX (s γ) = γ)
      (H : OpenSubgroup (ArithmeticFirstQuotient πX.toMonoidHom.ker))
      (_hH : s.range ≤ H.toSubgroup),
      let HY := transportFirstOpenSubgroup sigma πX πY e he H
      let AX := openSubgroupCover (fiber (xiX ≫ Limits.pullback.snd b fX))
        (firstCoverArithmeticSubgroup πX.toMonoidHom.ker H)
      let AY := openSubgroupCover (fiber (xiY ≫ Limits.pullback.snd b fY))
        (firstCoverArithmeticSubgroup πY.toMonoidHom.ker HY)
      ∀ {CX CY : Scheme.{uGeom}} (cX : CX ⟶ Spec (.of k)) (cY : CY ⟶ Spec (.of k))
        [IsProper cX] [SmoothOfRelativeDimension 1 cX] [GeometricallyIntegral cX]
        [IsProper cY] [SmoothOfRelativeDimension 1 cY] [GeometricallyIntegral cY]
        (iX : AX.left ⟶ CX) (iY : AY.left ⟶ CY)
        [IsOpenImmersion iX] [IsOpenImmersion iY]
        (_hiX : iX ≫ cX = AX.hom ≫ fX) (_hiY : iY ≫ cY = AY.hom ≫ fY),
        Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) cX) ↔
          Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) cY) := by
  intro πX πY _compactKerX _compactKerY e he s hs H hH HY AX AY CX CY cX cY
    _properX _smoothX _geomX _properY _smoothY _geomY iX iY _openX _openY hiX hiY
  let : Fintype k := Fintype.ofFinite k
  let _overAX : AX.left.Over (Spec (.of k)) := ⟨AX.hom ≫ fX⟩
  let _overAY : AY.left.Over (Spec (.of k)) := ⟨AY.hom ≫ fY⟩
  let _overCX : CX.Over (Spec (.of k)) := ⟨cX⟩
  let _overCY : CY.Over (Spec (.of k)) := ⟨cY⟩
  have : IsProper (CX ↘ Spec (.of k)) := _properX
  have : SmoothOfRelativeDimension 1 (CX ↘ Spec (.of k)) := _smoothX
  have : GeometricallyIntegral (CX ↘ Spec (.of k)) := _geomX
  have : IsProper (CY ↘ Spec (.of k)) := _properY
  have : SmoothOfRelativeDimension 1 (CY ↘ Spec (.of k)) := _smoothY
  have : GeometricallyIntegral (CY ↘ Spec (.of k)) := _geomY
  let e₁ := firstEquivOfMarked sigma πX πY e he
  let sY := e₁.toMulEquiv.toMonoidHom.comp s
  have hsY (γ : L ≃ₐ[k] L) : arithmeticFirstProjection πY (sY γ) = γ :=
    (firstEquivOfMarked_over_base sigma πX πY e he (s γ)).trans (hs γ)
  have hHY : sY.range ≤ HY.toSubgroup := by
    rintro z ⟨γ, rfl⟩
    change e₁.symm (e₁ (s γ)) ∈ H
    rw [e₁.symm_apply_apply]
    exact hH ⟨γ, rfl⟩
  have hAX : ConnectedSpace ↑(Limits.pullback b (AX.hom ≫ fX)) :=
    connectedSpace_firstSectionCover k L X fX xiX H s hs hH
  have hAY : ConnectedSpace ↑(Limits.pullback b (AY.hom ≫ fY)) :=
    connectedSpace_firstSectionCover k L Y fY xiY HY sY hsY hHY
  have : CompactSpace ((Functor.fromPUnit X).obj AX.right) :=
    inferInstanceAs (CompactSpace X)
  have : CompactSpace ((Functor.fromPUnit Y).obj AY.right) :=
    inferInstanceAs (CompactSpace Y)
  have : CompactSpace AX.left := QuasiCompact.compactSpace_of_compactSpace AX.hom
  have : CompactSpace AY.left := QuasiCompact.compactSpace_of_compactSpace AY.hom
  have : CompactSpace ↑(Limits.pullback b (AX.hom ≫ fX)) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.fst b (AX.hom ≫ fX))
  have : CompactSpace ↑(Limits.pullback b (AY.hom ≫ fY)) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.fst b (AY.hom ≫ fY))
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  have : ConnectedSpace ↑(Limits.pullback b (AX.left ↘ Spec (.of k))) := hAX
  have : ConnectedSpace ↑(Limits.pullback b (AY.left ↘ Spec (.of k))) := hAY
  have : CompactSpace ↑(Limits.pullback b (AX.left ↘ Spec (.of k))) :=
    inferInstanceAs (CompactSpace ↑(Limits.pullback b (AX.hom ≫ fX)))
  have : CompactSpace ↑(Limits.pullback b (AY.left ↘ Spec (.of k))) :=
    inferInstanceAs (CompactSpace ↑(Limits.pullback b (AY.hom ≫ fY)))
  obtain ⟨E, hE⟩ := exists_markedSectionCover_frobeniusEquiv
    k L fX fY xiX xiY hXX hXL hYX hYL sigma (p : ℕ) hpSigma e he s hs H hH
  exact nonempty_rationalPoints_iff_of_openH1_equivariant k L
    iX iY hiX hiY p q hpq E hE

end AnabelianGeometry.FiniteField
