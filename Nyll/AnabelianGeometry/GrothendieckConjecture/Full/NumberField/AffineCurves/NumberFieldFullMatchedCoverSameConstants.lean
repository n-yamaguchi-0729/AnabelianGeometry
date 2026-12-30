/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullMatchedCoverPointedGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ThreeStepCoverConstants
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Transporting normal covers over common full constants -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The target normal cover and its proper compactification are constructed
from the transported original open subgroup. Its full constants can be
identified with the source full constants inside the same closure. -/
theorem exists_fullMatched_normalCover_over_commonConstants
    (k E K : Type) [Field k] [PerfectField k] [Field E] [Field K] [IsAlgClosed K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K] [_root_.IsGalois k K]
    {X Y D : Scheme} [IsIntegral X] [IsNormalIntegral X]
    [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y] [IsIntegral D]
    (f : X ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper d]
    [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d]
    (j : Y ⟶ D) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    [GeometricallyConnected f] [GeometricallyConnected (j ≫ d)]
    (A : FiniteEtale X) [IsGalois A]
    (c : A.left ⟶ Spec (.of E)) [GeometricallyConnected c]
    (hc : A.hom ≫ f = c ≫ Spec.algebraMap k E)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y) (w : (fiber x).obj A)
    (Φ : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y))
    (hΦ : ∀ z, arithmeticFundamentalGroupHom k K (j ≫ d) y (Φ z) =
      arithmeticFundamentalGroupHom k K f x z) :
    ∃ (B : FiniteEtale Y) (_ : IsGalois B) (v : (fiber y).obj B)
      (D' : Scheme) (d' : D' ⟶ Spec (.of E)) (i : B.left ⟶ D'),
      IsProper d' ∧ SmoothOfRelativeDimension 1 d' ∧ GeometricallyIntegral d' ∧
      IsOpenImmersion i ∧ GeometricallyIntegral (i ≫ d') ∧
      B.hom ≫ j ≫ d = (i ≫ d') ≫ Spec.algebraMap k E ∧
      MulAction.stabilizer π₁ᵉᵗ(y) v =
        (MulAction.stabilizer π₁ᵉᵗ(x) w).comap Φ.symm.toMonoidHom := by
  let : Algebra k D.functionField := (baseToFunctionField d).toAlgebra
  let M := CurveModel.ofSmoothProperCurve d
  let jM : Y ⟶ M.C := j
  let : IsOpenImmersion jM := inferInstanceAs (IsOpenImmersion j)
  let : QuasiCompact jM := inferInstanceAs (QuasiCompact j)
  let : QuasiSeparated jM := inferInstanceAs (QuasiSeparated j)
  let H : OpenNormalSubgroup π₁ᵉᵗ(x) :=
    ⟨⟨MulAction.stabilizer π₁ᵉᵗ(x) w, stabilizer_isOpen _ w⟩,
      stabilizer_normal_of_isGalois (fiber x) A w⟩
  let H₂ := ProCGroups.OpenNormalSubgroup.comap Φ.symm.toMonoidHom Φ.symm.continuous_toFun H
  obtain ⟨B, hGalois, z, hz, eB, heB, hBdata⟩ :=
    exists_galoisCover_fullConstants_of_normalSubgroup_of_perfectField k K D.functionField
      M jM y H₂.toOpenSubgroup
  let : IsGalois B := hGalois
  let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  let : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  let g := j ≫ d
  let : GeometricallyConnected g := inferInstanceAs (GeometricallyConnected (j ≫ d))
  let cB₀ : B.left ⟶ Spec (.of k) :=
    (show B.left ⟶ Y from B.hom) ≫ jM ≫ M.toBase
  let : Algebra k B.left.functionField := (baseToFunctionField cB₀).toAlgebra
  let E₂ := algebraicClosure k B.left.functionField
  let qB := connectedCoverGenericComposite B ≫ jM
  let jB := connectedCoverCompactificationInclusion jM B
  let : IsOpenImmersion jB := inferInstance
  obtain ⟨_, cB, σ, _, hProper, hSmooth, hGeom, _, hGeomOpen, hOpenComp, _⟩ := hBdata
  let : Algebra E₂ K := σ.toRingHom.toAlgebra
  let : IsScalarTower k E₂ K := IsScalarTower.of_algHom σ
  let : IsSepClosure E₂ K :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E₂ K⟩
  let : GeometricallyIntegral (jB ≫ cB) := hGeomOpen
  let : GeometricallyConnected (jB ≫ cB) :=
    GeometricallyIrreducible.geometricallyConnected (jB ≫ cB)
  let v := (fiberObjEquivHom y B).symm (Over.homMk z hz)
  have hV : MulAction.stabilizer π₁ᵉᵗ(y) v = H₂.toSubgroup :=
    liftedFiberPoint_stabilizer_eq_of_groupEquiv y B z hz _ eB
      (fun a => (heB a).trans (pointedFundamentalGroupHom_apply B.hom z y hz a))
  let xA := A.left.genericExtensionMorphism (SeparableClosure A.left.functionField)
  let yB := B.left.genericExtensionMorphism (SeparableClosure B.left.functionField)
  obtain ⟨s, hs⟩ := exists_arithmetic_preserving_fiberIso k K f (xA ≫ A.hom) x
  obtain ⟨t, ht⟩ := exists_arithmetic_preserving_fiberIso k K g (yB ≫ B.hom) y
  obtain ⟨r, hr⟩ := exists_fullGroupEquiv_of_matchedNormalCoverPaths
    A B x y xA yB s t w v Φ hV
  have hMark (a : π₁ᵉᵗ(xA)) :
      arithmeticFundamentalGroupHom k K g (yB ≫ B.hom) (fundamentalGroupHom B.hom yB (r a)) =
        arithmeticFundamentalGroupHom k K f (xA ≫ A.hom) (fundamentalGroupHom A.hom xA a) := by
    let q := arithmeticFundamentalGroupHom k K g y
    exact (ht _).symm.trans ((congrArg q (hr a)).trans ((hΦ _).trans (hs _)))
  obtain ⟨θ, _, _⟩ :=
    exists_unique_fullConstantAlgEquiv_of_native_normalCoverSquare k E E₂ K
      f g A B c (jB ≫ cB) hc hOpenComp.symm xA yB r hMark
  let τ : Spec (.of E₂) ≅ Spec (.of E) := Scheme.Spec.mapIso θ.toRingEquiv.toCommRingCatIso.op
  let d' : qB.normalization ⟶ Spec (.of E) := cB ≫ τ.hom
  have hτ : τ.hom ≫ Spec.algebraMap k E = Spec.algebraMap k E₂ := by
    change Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext θ.commutes
  let : IsProper cB := hProper
  let : SmoothOfRelativeDimension 1 cB := hSmooth
  have hG : MorphismProperty.RespectsIso (@GeometricallyIntegral : MorphismProperty Scheme) := by
    rw [GeometricallyIntegral.eq_geometrically, geometrically_eq_universally]
    exact MorphismProperty.universally_respectsIso _
  let hGeom' : GeometricallyIntegral d' :=
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyIntegral cB τ.hom).2 hGeom
  refine ⟨B, hGalois, v, qB.normalization, d', jB, inferInstance,
    smoothOfRelativeDimension_comp 1 0 cB τ.hom, hGeom', inferInstance,
    GeometricallyIntegral.comp_of_isOpenImmersion jB d', ?_, hV⟩
  change cB₀ = (jB ≫ cB ≫ τ.hom) ≫ Spec.algebraMap k E
  rw [Category.assoc, Category.assoc, hτ]
  exact hOpenComp.symm

end AnabelianGeometry.ArithmeticIsomorphisms
