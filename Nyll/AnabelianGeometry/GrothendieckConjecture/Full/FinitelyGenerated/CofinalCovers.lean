/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricCoverHyperbolicity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.FinitelyGenerated.MatchedCoverRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.NumberField.AffineCurves.NumberFieldFullMatchedCoverSameConstants
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedExtensions
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint

/-! # Reconstruction in every finite quotient over a finitely generated field -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

open ProCGroups.ProC

/-- Choose the Galois cover of the exact inverse image of a prescribed
open normal subgroup. Its constants are finite over the ground field and
its geometric component is hyperbolic by Riemann–Hurwitz. The descended
map realizes the full geometric comparison in the prescribed quotient. -/
theorem exists_finitelyGeneratedCofinalFullCover_geometricRealization
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    {C D X Y : Scheme} [IsIntegral C] [IsIntegral D] [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i] :
    let K := AlgebraicClosure k
    let f := j ≫ c
    let g := i ≫ d
    let b := Spec.algebraMap k K
    let Xbar := (pullback b f : Scheme)
    let Ybar := (pullback b g : Scheme)
    let hIntXbar : IsIntegral Xbar := originalGeometricOpen_isIntegral k K c j
    let hIntYbar : IsIntegral Ybar := originalGeometricOpen_isIntegral k K d i
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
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
    (0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ)) →
    ∀ (Φ : π₁ᵉᵗ(x₀) ≃ₜ* π₁ᵉᵗ(y₀)) (_hΦ : ∀ z, q (Φ z) = p z)
      (ΦG : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)),
    (∀ z, fundamentalGroupHom (pullback.snd b g) y (ΦG z) =
      Φ (fundamentalGroupHom (pullback.snd b f) x z)) →
    ∀ N₀ : OpenNormalSubgroup π₁ᵉᵗ(y₀),
    let proj := ((ProCGroups.ProC.OpenNormalSubgroup.quotientProj N₀).comp
      (fundamentalGroupHom (pullback.snd b g) y)).toMonoidHom
    ∃ (J : Xbar ≅ Ybar) (_hJ : J.hom ≫ pullback.fst b g = pullback.fst b f),
      (∀ tJ : fiber (x ≫ J.hom) ≅ fiber y, geometricAbelianMap x y J.hom tJ =
        ContinuousMonoidHom.ofClass (TopologicalAbelianization.congr ΦG)) ∧
      ∀ tJ : fiber (x ≫ J.hom) ≅ fiber y, ∃ c₀ : π₁ᵉᵗ(y),
        ∀ z : π₁ᵉᵗ(x), proj (tJ.conjAut (fundamentalGroupHom J.hom x z)) =
          proj (c₀ * ΦG z * c₀⁻¹) := by
  intro K f g b Xbar Ybar hXi hYi M N Ω Λ hIrrX hIrrY algX algY x y x₀ y₀ p q
    hHyper Φ hΦ ΦG hΦG N₀ proj
  let : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion j c
  let : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion i d
  let : GeometricallyConnected f := GeometricallyIrreducible.geometricallyConnected f
  let : GeometricallyConnected g := GeometricallyIrreducible.geometricallyConnected g
  let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 j c
  let : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 i d
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  let : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral f
  let : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral g
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  let : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  let : QuasiCompact j := quasiCompact_of_compactSpace j
  let : QuasiSeparated j := QuasiSeparated.of_quasiSeparatedSpace j
  let : QuasiCompact i := quasiCompact_of_compactSpace i
  let : QuasiSeparated i := QuasiSeparated.of_quasiSeparatedSpace i
  let H := ProCGroups.OpenNormalSubgroup.comap Φ.toMonoidHom Φ.continuous_toFun N₀
  let : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
  let R := CurveModel.ofSmoothProperCurve c
  let jR : X ⟶ R.C := j
  let : IsOpenImmersion jR := inferInstanceAs (IsOpenImmersion j)
  let : QuasiCompact jR := inferInstanceAs (QuasiCompact j)
  let : QuasiSeparated jR := inferInstanceAs (QuasiSeparated j)
  obtain ⟨S, hS, z, hz, eS, heS, geom⟩ :=
    exists_galoisCover_fullConstants_of_normalSubgroup_of_perfectField k K C.functionField
      R jR x₀ H.toOpenSubgroup
  let : IsGalois S := hS
  let s := (fiberObjEquivHom x₀ S).symm (Over.homMk z hz)
  have hs : MulAction.stabilizer π₁ᵉᵗ(x₀) s = H.toSubgroup :=
    liftedFiberPoint_stabilizer_eq_of_groupEquiv x₀ S z hz _ eS
      (fun a => (heS a).trans (pointedFundamentalGroupHom_apply S.hom z x₀ hz a))
  let : IsIntegral S.left := isIntegral_left_of_isConnected_finiteEtale S
  let fS : S.left ⟶ Spec (.of k) := S.hom ≫ jR ≫ R.toBase
  let : Algebra k S.left.functionField := (baseToFunctionField (C := S.left) fS).toAlgebra
  let E := algebraicClosure k S.left.functionField
  let nS := connectedCoverGenericComposite S ≫ jR
  let jS : S.left ⟶ nS.normalization := connectedCoverCompactificationInclusion jR S
  let : IsOpenImmersion jS := inferInstance
  obtain ⟨hE, cS, σ, _, hSP, hSS, hSG, _, hGopen, hOpenComp, -⟩ := geom
  let : Module.Finite k E := hE
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let : Field.FG E := FieldTheory.fg_of_finiteDimensional k E inferInstance
  let : Algebra E K := σ.toRingHom.toAlgebra
  let : IsScalarTower k E K := IsScalarTower.of_algHom σ
  let : IsSepClosure E K :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E K⟩
  let : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  let : IsProper cS := hSP
  let : SmoothOfRelativeDimension 1 cS := hSS
  let : GeometricallyIntegral cS := hSG
  let : IsIntegral nS.normalization := GeometricallyIntegral.isIntegral_of_subsingleton cS
  let : GeometricallyIntegral (jS ≫ cS) := hGopen
  let : GeometricallyConnected (jS ≫ cS) :=
    GeometricallyIrreducible.geometricallyConnected (jS ≫ cS)
  obtain ⟨T, hT, t₀, CT, cT, jT, hTP, hTS, hTG, hTopen, _, hCoverT, hTstab⟩ :=
    exists_fullMatched_normalCover_over_commonConstants k E K f d i S (jS ≫ cS)
      hOpenComp.symm x₀ y₀ s Φ hΦ
  let : IsGalois T := hT
  let : IsIntegral T.left := isIntegral_left_of_isConnected_finiteEtale T
  let : IsFiniteEtale S.hom := S.prop
  let : IsFiniteEtale T.hom := T.prop
  let : CompactSpace S.left := QuasiCompact.compactSpace_of_compactSpace (Y := X) S.hom
  let : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace (Y := Y) T.hom
  let : QuasiSeparatedSpace S.left := quasiSeparatedSpace_of_quasiSeparated (Y := X) S.hom
  let : QuasiSeparatedSpace T.left := quasiSeparatedSpace_of_quasiSeparated (Y := Y) T.hom
  let : IsProper cT := hTP
  let : SmoothOfRelativeDimension 1 cT := hTS
  let : GeometricallyIntegral cT := hTG
  let : IsOpenImmersion jT := hTopen
  have hHyperS := hyperbolic_of_finiteEtale_over_fullConstants
    k E K c cS j jS S.hom hOpenComp.symm hHyper
  have hTsub : MulAction.stabilizer π₁ᵉᵗ(y₀) t₀ ≤ N₀.toSubgroup := by
    intro z hz
    have hz' : z ∈ (MulAction.stabilizer π₁ᵉᵗ(x₀) s).comap Φ.symm.toMonoidHom := hTstab ▸ hz
    have hmem : Φ.symm z ∈ H.toSubgroup := by
      rw [← hs]
      exact hz'
    have hz'' : Φ (Φ.symm z) ∈ N₀.toSubgroup := hmem
    exact (Φ.apply_symm_apply z) ▸ hz''
  exact exists_geometricIso_of_hyperbolic_matchedFullCovers
    k E K c d j i S T cS cT jS jT hOpenComp.symm hCoverT hHyperS
    Φ hΦ ΦG hΦG s t₀ hTstab N₀ hTsub

end AnabelianGeometry.ArithmeticIsomorphisms
