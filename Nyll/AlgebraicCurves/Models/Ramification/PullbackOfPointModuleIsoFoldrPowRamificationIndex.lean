/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
public import Nyll.AlgebraicCurves.Models.Ramification.Ramification
public import Nyll.AlgebraicCurves.Models.FiniteFlatFinitePresentationSurjective
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackFoldrTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulModuleIsoTensor
import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso
import Nyll.AlgebraicCurves.Models.EqGenusFFEllSubEllEq

/-! # Fibres of point divisors after base change by the identity -/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso.AlgebraicGeometry.BCKerGlue

universe u v

namespace AlgebraicCurve.CurveModel

private theorem graphIdeal {k : Type u} [Field k] {F : Type v} [Field F] [Algebra k F]
    (M : CurveModel k F)
    (x : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) :
    (RelEffCartierDiv.ofPoint M.toBase x.val x.property).I =
      x.val.ker.comap (pullback.fst M.toBase (𝟙 (Spec (.of k)))) := by
  rw [RelEffCartierDiv.ofPoint_I]
  exact (ker_comap_eq_ker _ _ _ (graphOver_fst M.toBase x.val x.property)).symm

theorem pullback_pointIdeal_eq_ramification_of_pointEquivPlace_comp_eq_restrictAlong
    {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra k F] [HasPrincipalDivisors k F] {F' : Type v} [Field F']
      [Algebra k F'] [HasPrincipalDivisors k F']
    (M : CurveModel k F) (M' : CurveModel k F')
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral)
    (g : M'.C ⟶ M.C) (hg : g ≫ M.toBase = M'.toBase)
    (hgφ : ∀ x' : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _},
      M.pointEquivPlace ⟨x'.val ≫ g,
        by rw [Category.assoc, hg]; exact x'.property⟩ = (M'.pointEquivPlace x').restrictAlong φ hφ)
    (gk : pullback M'.toBase (𝟙 (Spec (CommRingCat.of k))) ⟶ pullback M.toBase (𝟙 (Spec
      (CommRingCat.of k))))
    (hgk₁ : gk ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g)
    (x : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) :
    (RelEffCartierDiv.ofPoint M.toBase x.val x.property).I.comap gk =
      ∏ w ∈ Place.fiberAlong φ hφ (M.pointEquivPlace x),
        (RelEffCartierDiv.ofPoint M'.toBase (M'.pointEquivPlace.symm w).val
          (M'.pointEquivPlace.symm w).property).I ^ Place.ramificationIndexAlong φ w := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower k F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  obtain ⟨curve, finite⟩ := M.coordinateFieldProperties
  obtain ⟨curve', finite'⟩ := M'.coordinateFieldProperties
  obtain ⟨fin, flat, fp, _⟩ :=
    finite_flat_surjective_of_pointEquivPlace_comp_eq_restrictAlong M M' φ hφ g hg hgφ
  have eq := M.ker_comap_eq_prod_ker_pow_ramificationIndex M' g hg (fun y q h =>
    (hgφ y).symm.trans (congrArg M.pointEquivPlace (Subtype.ext h))) x
  rw [graphIdeal M x, ← Scheme.IdealSheafData.comap_comp, hgk₁,
    Scheme.IdealSheafData.comap_comp, eq, Stacks.IdealSheaf.comap_finset_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  exact (Stacks.IdealSheaf.comap_pow _ _ _).trans (congrArg
    (fun I => I ^ Place.ramificationIndexAlong φ w) (graphIdeal M'
      (M'.pointEquivPlace.symm w)).symm)

private theorem fibreProduct {X : Scheme.{u}} {ι : Type*} (J : ι → X.IdealSheafData)
    (hJ : ∀ i, (J i).IsInvertible) (l : List ι) :
    (l.map J).prod.IsInvertible ∧
      Nonempty ((l.map J).prod.module ≅ l.foldr (fun i N => (J i).module ⊗ N) (𝟙_ X.Modules)) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, Scheme.IdealSheafData.one_eq_top]
    exact ⟨Scheme.IdealSheafData.isInvertible_top, ⟨Scheme.IdealSheafData.topModuleIso⟩⟩
  | cons i l ih =>
    obtain ⟨line, ⟨e⟩⟩ := ih
    obtain ⟨mul⟩ := (hJ i).nonempty_mul_module_iso_tensor line
    exact ⟨(hJ i).mul line, ⟨mul ≪≫ whiskerLeftIso _ e⟩⟩

theorem pullback_pointModule_iso_ramification_of_pointEquivPlace_comp_eq_restrictAlong
    {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra k F] [HasPrincipalDivisors k F] {F' : Type v} [Field F']
      [Algebra k F'] [HasPrincipalDivisors k F']
    (M : CurveModel k F) (M' : CurveModel k F')
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral)
    (g : M'.C ⟶ M.C) (hg : g ≫ M.toBase = M'.toBase)
    (hgφ : ∀ x' : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _},
      M.pointEquivPlace ⟨x'.val ≫ g,
        by rw [Category.assoc, hg]; exact x'.property⟩ = (M'.pointEquivPlace x').restrictAlong φ hφ)
    (gk : pullback M'.toBase (𝟙 (Spec (CommRingCat.of k))) ⟶ pullback M.toBase (𝟙 (Spec
      (CommRingCat.of k))))
    (hgk₁ : gk ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g) (_hgk₂ : gk ≫ pullback.snd _ _ =
      pullback.snd _ _)
    (x : {q : Spec (CommRingCat.of k) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) :
    Nonempty ((Scheme.Modules.pullback gk).obj
      (RelEffCartierDiv.ofPoint M.toBase x.val x.property).I.module
      ≅
      ((Place.fiberAlong φ hφ (M.pointEquivPlace x)).toList.foldr
        (fun W N => ((RelEffCartierDiv.ofPoint M'.toBase (M'.pointEquivPlace.symm W).val
          (M'.pointEquivPlace.symm W).property).I ^
          (Place.ramificationIndexAlong φ W)).module ⊗ N)
        (𝟙_ (pullback M'.toBase (𝟙 (Spec (CommRingCat.of k)))).Modules))) := by
  classical
  let D := RelEffCartierDiv.ofPoint M.toBase x.val x.property
  let J (w : Place k F') := (RelEffCartierDiv.ofPoint M'.toBase
    (M'.pointEquivPlace.symm w).val (M'.pointEquivPlace.symm w).property).I ^
      Place.ramificationIndexAlong φ w
  let S := Place.fiberAlong φ hφ (M.pointEquivPlace x)
  have eq : D.I.comap gk = (S.toList.map J).prod :=
    (pullback_pointIdeal_eq_ramification_of_pointEquivPlace_comp_eq_restrictAlong
      M M' φ hφ g hg hgφ gk hgk₁ x).trans (Finset.prod_map_toList S J).symm
  obtain ⟨line, ⟨tensor⟩⟩ := fibreProduct J
    (fun w => (RelEffCartierDiv.isInvertible_I _).pow _) S.toList
  have pulled : (D.I.comap gk).IsInvertible := eq.symm ▸ line
  have iso := D.isInvertible_I.isIso_pullbackModuleComparison gk pulled
  exact ⟨@asIso _ _ _ _ (Stacks.Divisors.pullbackIdealSheafComapMap gk D.I) iso ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.module eq) ≪≫ tensor⟩

end AlgebraicCurve.CurveModel
