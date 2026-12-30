/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.NumberField.AffineCurves.NumberFieldFullMatchedCoverRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.NumberField.AffineCurves.NumberFieldFullMatchedCoverSameConstants
public import Nyll.AnabelianGeometry.FiniteField.Inertia.CofinalBoundaryCovers
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint

/-! # Cofinal full-cover reconstruction over number fields -/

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

/-- Every prescribed arithmetic finite quotient is dominated by an actual
reconstruction of matched large-boundary normal covers over their full
constants. The descended geometric isomorphism supplies conjugacy in
that finite quotient and realizes the full geometric abelian action. -/
theorem exists_numberFieldCofinalFullCover_geometricRealization
    (k : Type) [Field k] [NumberField k] {C D : Scheme} [IsIntegral C] [IsIntegral D]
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
    (0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ)) →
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
  intro K hUne hVne hUi hVi f g b Xbar Ybar hXi hYi M N Ω Λ hIrrX hIrrY algX algY x y x₀ y₀ p q
    hHyper Φ hΦ ΦG hΦG N₀ proj
  let : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion U.ι c
  let : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
  let : GeometricallyConnected f := GeometricallyIrreducible.geometricallyConnected f
  let : GeometricallyConnected g := GeometricallyIrreducible.geometricallyConnected g
  let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 U.ι c
  let : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 V.ι d
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  let : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral f
  let : IsNormalIntegral V := Smooth.isNormalIntegral_of_isIntegral g
  let : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  let : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  let : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  let : QuasiCompact V.ι := quasiCompact_of_compactSpace V.ι
  let : QuasiSeparated V.ι := inferInstance
  let H := ProCGroups.OpenNormalSubgroup.comap Φ.toMonoidHom Φ.continuous_toFun N₀
  obtain ⟨A, hA, a, ha⟩ := exists_galois_object_point_stabilizer_eq_any_universe (fiber x₀) H
  let : IsGalois A := hA
  obtain ⟨S, hS, s, t, ht, hSI, geom⟩ :=
    exists_pointed_galois_cover_three_boundary_domination_of_perfectField k K c U x₀ A a hHyper
  let : IsGalois S := hS
  let : IsIntegral S.left := hSI
  let fS : S.left ⟶ Spec (.of k) := S.hom ≫ U.ι ≫ c
  let : Algebra k S.left.functionField := (baseToFunctionField (C := S.left) fS).toAlgebra
  let E := algebraicClosure k S.left.functionField
  let nS := connectedCoverGenericComposite S ≫ U.ι
  let jS : S.left ⟶ nS.normalization := connectedCoverCompactificationInclusion U.ι S
  obtain ⟨hE, cS, σ, _, hSP, hSS, hSG, _, hGopen, hOpenComp, _, hThreeS⟩ := geom
  let : Module.Finite k E := hE
  let : NumberField E := NumberField.of_module_finite k E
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
    exists_fullMatched_normalCover_over_commonConstants k E K f d V.ι S (jS ≫ cS)
      hOpenComp.symm x₀ y₀ s Φ hΦ
  let : IsGalois T := hT
  let : IsIntegral T.left := isIntegral_left_of_isConnected_finiteEtale T
  let : IsFiniteEtale S.hom := S.prop
  let : IsFiniteEtale T.hom := T.prop
  let : IsAffine S.left := isAffine_of_isAffineHom (show S.left ⟶ U from S.hom)
  let : IsAffine T.left := isAffine_of_isAffineHom (show T.left ⟶ V from T.hom)
  let : IsProper cT := hTP
  let : SmoothOfRelativeDimension 1 cT := hTS
  let : GeometricallyIntegral cT := hTG
  let : IsOpenImmersion jT := hTopen
  have hSsub : MulAction.stabilizer π₁ᵉᵗ(x₀) s ≤ H.toSubgroup := by
    rw [← ha]
    intro z hz
    change z • s = s at hz
    change z • a = a
    calc
      z • a = z • (fiber x₀).map t s := congrArg (z • ·) ht.symm
      _ = (fiber x₀).map t (z • s) := mulAction_naturality (fiber x₀) z t s
      _ = a := (congrArg ((fiber x₀).map t) hz).trans ht
  have hTsub : MulAction.stabilizer π₁ᵉᵗ(y₀) t₀ ≤ N₀.toSubgroup := by
    intro z hz
    have hz' : z ∈ (MulAction.stabilizer π₁ᵉᵗ(x₀) s).comap Φ.symm.toMonoidHom := hTstab ▸ hz
    have hz'' : Φ (Φ.symm z) ∈ N₀.toSubgroup := hSsub hz'
    exact (Φ.apply_symm_apply z) ▸ hz''
  exact exists_geometricIso_with_finiteConjugacy_of_matchedFullCovers
    k E K c d U.ι V.ι S T cS cT jS jT hOpenComp.symm hCoverT hThreeS
    Φ hΦ ΦG hΦG s t₀ hTstab N₀ hTsub

end AnabelianGeometry.ArithmeticIsomorphisms
