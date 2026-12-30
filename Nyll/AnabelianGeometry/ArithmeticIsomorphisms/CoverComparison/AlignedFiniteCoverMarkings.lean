/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.AlignedArithmeticCoverInclusion
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GenericCoverSourcePath
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteEtaleGenericAmbientEquiv
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullConstantGeometricCover
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisSurjectivity

/-! # Compatible native markings for an actual finite étale cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- For the generic points of an actual dominant map, equality after an
ambient field isomorphism entails equality of the actual field embeddings. -/
private theorem genericCoverAmbientEquiv_functionFieldMap
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] (v : Y ⟶ X) (hv : DenseRange v)
    {Ω Λ : Type} [Field Ω] [Field Λ]
    [Algebra X.functionField Ω] [Algebra Y.functionField Λ]
    (a : Ω ≃+* Λ)
    (ha : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ X.genericExtensionMorphism Ω =
      Y.genericExtensionMorphism Λ ≫ v) :
    a.toRingHom.comp (algebraMap X.functionField Ω) =
      (algebraMap Y.functionField Λ).comp (v.denseFieldMap hv) := by
  have h : CommRingCat.ofHom (a.toRingHom.comp (algebraMap X.functionField Ω)) =
      CommRingCat.ofHom ((algebraMap Y.functionField Λ).comp (v.denseFieldMap hv)) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
      Category.assoc, Category.assoc, Spec_functionFieldMap_fromSpecStalk v hv, ← Category.assoc]
    exact ha
  exact congrArg CommRingCat.Hom.hom h

/-- The native aligned geometric markings on a finite étale cover and its
base admit compatible paths. The arithmetic path preserves scalar
restriction, and its restriction to the geometric subgroup is the indicated
path for the same literal geometric cover. -/
theorem exists_alignedFiniteCover_genericPaths
    (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K] [IsAlgClosed K] [CharZero K]
    [IsFiniteEtale (Spec.algebraMap k E)]
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] [IsNormalIntegral Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of E))
    (v : Y ⟶ X) [IsFiniteEtale v] [Surjective v]
    (h : v ≫ f = g ≫ Spec.algebraMap k E) :
    let b := Spec.algebraMap k K
    let c := Spec.algebraMap E K
    let U := (pullback b f : Scheme)
    let V := (pullback c g : Scheme)
    let p := pullback.snd b f
    let q := pullback.snd c g
    ∀ [IsIntegral U] [IsNormalIntegral U] [IsIntegral V]
      (M : TameGenericMarking k K f) (N : TameGenericMarking E K g),
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let x₀ := X.genericExtensionMorphism Ω
    let y₀ := Y.genericExtensionMorphism Λ
    ∃ (w : V ⟶ U) (_ : IsFiniteEtale w)
      (s : fiber (y₀ ≫ v) ≅ fiber x₀) (t : fiber (y ≫ w) ≅ fiber x),
      w ≫ p = q ≫ v ∧
      w ≫ pullback.fst b f = pullback.fst c g ∧
      (∀ z : π₁ᵉᵗ(y₀), arithmeticFundamentalGroupHom k K f x₀
          (s.conjAut (fundamentalGroupHom v y₀ z)) =
        (arithmeticFundamentalGroupHom E K g y₀ z).restrictScalars k) ∧
      ∀ z : π₁ᵉᵗ(y),
        s.conjAut (fundamentalGroupHom v y₀
          (pointedFundamentalGroupHom q y y₀ N.overOriginal z)) =
        pointedFundamentalGroupHom p x x₀ M.overOriginal
          (t.conjAut (fundamentalGroupHom w y z)) := by
  intro b c U V p q hU hUₙ hV M N Ω Λ algU algV x y x₀ y₀
  let : Algebra k Ω := M.baseAlgebra
  let : Algebra E Λ := N.baseAlgebra
  let : Algebra K Ω := M.geometricAlgebra
  let : Algebra K Λ := N.geometricAlgebra
  let : IsScalarTower k K Ω := M.coefficientTower
  let : IsScalarTower E K Λ := N.coefficientTower
  let : IsSepClosure U.functionField Ω := M.geometricClosure
  let : IsSepClosure V.functionField Λ := N.geometricClosure
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let : CharZero Λ := charZero_of_injective_algebraMap (algebraMap K Λ).injective
  let : IsAlgClosure U.functionField Ω := inferInstance
  let : IsAlgClosure V.functionField Λ := inferInstance
  obtain ⟨w, hFinite, hw₁, hw₂⟩ :=
    exists_geometric_finiteEtale_over_fullConstants k E K f g v h
  let : IsFiniteEtale w := hFinite
  obtain ⟨a, ha⟩ := exists_finiteEtale_genericAmbientEquiv w Ω Λ
  have haK : a.toRingHom.comp (algebraMap K Ω) = algebraMap K Λ := by
    have he : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ ξ K Ω = ξ K Λ := by
      rw [← M.overCoefficient, ← Category.assoc, ha, Category.assoc, hw₁, N.overCoefficient]
    have hMap : CommRingCat.ofHom (a.toRingHom.comp (algebraMap K Ω)) =
        CommRingCat.ofHom (algebraMap K Λ) := by
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      exact he
    exact congrArg CommRingCat.Hom.hom hMap
  have ha₀ : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ x₀ = y₀ ≫ v := by
    change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ X.genericExtensionMorphism Ω =
      Y.genericExtensionMorphism Λ ≫ v
    rw [← M.overOriginal, ← Category.assoc, ha, Category.assoc,
      hw₂, ← Category.assoc, N.overOriginal]
  let aSpec := Scheme.Spec.mapIso a.toCommRingCatIso.op
  let s := (fiberSourceIso x₀ aSpec ≪≫ eqToIso (congrArg fiber ha₀)).symm
  let t := (fiberSourceIso x aSpec ≪≫ eqToIso (congrArg fiber ha)).symm
  refine ⟨w, hFinite, s, t, hw₂, hw₁, ?_, ?_⟩
  · let : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let : Algebra E Y.functionField := (baseToFunctionField g).toAlgebra
    let : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let : IsScalarTower E Y.functionField Λ :=
      genericExtensionMorphism_scalarTower_of_coefficient g N.overBase
    let hv : DenseRange v := v.surjective.denseRange
    let : Algebra X.functionField Y.functionField := (v.denseFieldMap hv).toAlgebra
    have haF := genericCoverAmbientEquiv_functionFieldMap v hv a ha₀
    have hSurj := Inertia.absoluteGenericGaloisToFundamentalGroup_surjective Y Λ
    rw [Inertia.absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom] at hSurj
    exact arithmeticFundamentalGroupHom_alignedCoverInclusion k E K X.functionField
      Y.functionField Ω Λ f g v (X.fromSpecStalk (genericPoint X))
      (Y.fromSpecStalk (genericPoint Y)) a (fun z => DFunLike.congr_fun haF z)
      (fun z => DFunLike.congr_fun haK z) M.overBase N.overBase M.aligned N.aligned ha₀ hSurj
  · exact genericCoverSourcePath_square p q v w hw₂ x y aSpec ha
      x₀ y₀ M.overOriginal N.overOriginal ha₀

/-- The same comparison at points stated as the literal geometric projections. -/
theorem exists_alignedFiniteCover_paths_at_projectedPoints
    (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K] [IsAlgClosed K] [CharZero K]
    [IsFiniteEtale (Spec.algebraMap k E)]
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] [IsNormalIntegral Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of E))
    (v : Y ⟶ X) [IsFiniteEtale v] [Surjective v]
    (h : v ≫ f = g ≫ Spec.algebraMap k E) :
    let b := Spec.algebraMap k K
    let c := Spec.algebraMap E K
    let U := (pullback b f : Scheme)
    let V := (pullback c g : Scheme)
    let p := pullback.snd b f
    let q := pullback.snd c g
    ∀ [IsIntegral U] [IsNormalIntegral U] [IsIntegral V]
      (M : TameGenericMarking k K f) (N : TameGenericMarking E K g),
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    ∀ (x₀ : Spec (.of Ω) ⟶ X) (y₀ : Spec (.of Λ) ⟶ Y)
      (hx : x₀ = X.genericExtensionMorphism Ω) (hy : y₀ = Y.genericExtensionMorphism Λ),
    ∃ (w : V ⟶ U) (_ : IsFiniteEtale w)
      (s : fiber (y₀ ≫ v) ≅ fiber x₀) (t : fiber (y ≫ w) ≅ fiber x),
      w ≫ p = q ≫ v ∧
      w ≫ pullback.fst b f = pullback.fst c g ∧
      (∀ z : π₁ᵉᵗ(y₀), arithmeticFundamentalGroupHom k K f x₀
          (s.conjAut (fundamentalGroupHom v y₀ z)) =
        (arithmeticFundamentalGroupHom E K g y₀ z).restrictScalars k) ∧
      ∀ z : π₁ᵉᵗ(y),
        s.conjAut (fundamentalGroupHom v y₀
          (pointedFundamentalGroupHom q y y₀ (N.overOriginal.trans hy.symm) z)) =
        pointedFundamentalGroupHom p x x₀ (M.overOriginal.trans hx.symm)
          (t.conjAut (fundamentalGroupHom w y z)) := by
  intro b c U V p q hU hUₙ hV M N Ω Λ algU algV x y x₀ y₀ hx hy
  subst x₀
  subst y₀
  exact exists_alignedFiniteCover_genericPaths k E K f g v h M N

end AnabelianGeometry.ArithmeticIsomorphisms
