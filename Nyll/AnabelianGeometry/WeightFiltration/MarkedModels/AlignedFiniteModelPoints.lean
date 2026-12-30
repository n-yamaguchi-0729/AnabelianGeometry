module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GeometricConstantCoverComparison

/-! # One ambient point on the original curve and its finite rational model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace

namespace AnabelianGeometry.WeightFiltration

/-- A single original generic point and aligned coefficient embedding supply
both points over the algebraic closure and the native finite-cover point. The
actual projections and the actual rational model identify those points. -/
theorem exists_aligned_finiteModel_points
    (k E κ Ω : Type) [Field k] [Field E] [Field κ] [Field Ω] [Infinite E]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    [IsSepClosed κ] [IsSepClosure k κ] [Algebra.IsAlgebraic E κ]
    [IsAlgClosed Ω] [IsSepClosed Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [Algebra X.functionField Ω] [IsAlgClosure X.functionField Ω]
    [IsIntegral (pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f)]
    [IsIntegral (pullback (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f))]
    [IsIntegral (pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)]
    (hbase : X.genericExtensionMorphism Ω ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (X.genericExtensionMorphism Ω ≫ f) (ξ k κ)).some).symm)
    (s : Finset (Projectivization E (E × E)))
    (J : pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f ≅
      (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) :
    let c := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f
    let Y := pullback (Spec.map (CommRingCat.ofHom (algebraMap E κ))) c
    let U := pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f
    let V := originalFieldGeometricScheme E κ s
    let Jκ := rationalModelGeometricIso k E κ f s J hJ
    let T := geometricConstantCoverIso k E κ f
    let B := T.symm ≪≫ Jκ
    ∃ a : Y.functionField →+* Ω,
      let _AY : Algebra Y.functionField Ω := a.toAlgebra
      let _AV : Algebra V.functionField Ω := namedBaseTransportAmbientAlgebra Jκ Ω
      let _AU : Algebra U.functionField Ω := namedBaseTransportAmbientAlgebra B.symm Ω
      let : Module.IsTorsionFree U.functionField Ω :=
        DivisionSemiring.to_moduleIsTorsionFree
      let : Module.IsTorsionFree V.functionField Ω :=
        DivisionSemiring.to_moduleIsTorsionFree
      let x := X.genericExtensionMorphism Ω
      let y := Y.genericExtensionMorphism Ω
      let u := U.genericExtensionMorphism Ω
      let v := V.genericExtensionMorphism Ω
      IsAlgClosure Y.functionField Ω ∧ IsAlgClosure U.functionField Ω ∧
      IsAlgClosure V.functionField Ω ∧
      y ≫ T.hom = u ∧ y ≫ Jκ.hom = v ∧
      u ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f = ξ κ Ω ∧
      v ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
          ((rationalConfigurationOpen s).ι ≫ π E 1) = ξ κ Ω ∧
      u ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f = x ∧
      y ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E κ))) c =
        arithmeticConstantFieldLift k E κ f x ∧
      rationalConfigurationArithmeticBasePoint E κ s Ω =
        arithmeticConstantFieldLift k E κ f x ≫ J.hom := by
  intro c Y U V Jκ T B
  obtain ⟨a, ha⟩ := exists_alignedConstant_genericAmbient k E κ Ω f hbase halign
  refine ⟨a, ?_⟩
  intro AY AV AU hU hV x y u v
  obtain ⟨hY, hcoef, hxE, hx⟩ := ha
  let : IsAlgClosure Y.functionField Ω := hY
  have hyv : y ≫ Jκ.hom = v := namedBaseTransport_genericPoint Jκ Ω
  let : IsAlgClosure V.functionField Ω := namedBaseTransport_isAlgClosure Jκ Ω
  have hvu : v ≫ B.inv = u := namedBaseTransport_genericPoint B.symm Ω
  have hJT : Jκ.hom ≫ B.inv = T.hom := by
    change Jκ.hom ≫ Jκ.inv ≫ T.hom = T.hom
    exact Jκ.hom_inv_id_assoc T.hom
  have hyu : y ≫ T.hom = u :=
    (congrArg (y ≫ ·) hJT.symm).trans
      ((Category.assoc y Jκ.hom B.inv).symm.trans
        ((congrArg (· ≫ B.inv) hyv).trans hvu))
  have hUcoef : u ≫ pullback.fst _ f = ξ κ Ω := by
    rw [← hyu, Category.assoc, geometricConstantCoverIso_comp_coefficient]
    exact hcoef
  have hVcoef : v ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      ((rationalConfigurationOpen s).ι ≫ π E 1) = ξ κ Ω := by
    rw [← hyv, Category.assoc]
    simpa only [Jκ, rationalModelGeometricIso, asIso_hom, pullback.lift_fst, Category.comp_id]
      using hcoef
  have hUx : u ≫ pullback.snd _ f = x := by
    rw [← hyu, Category.assoc, geometricConstantCoverIso_comp_curve]
    exact hx
  have hVx : rationalConfigurationArithmeticBasePoint E κ s Ω =
      arithmeticConstantFieldLift k E κ f x ≫ J.hom := by
    change v ≫ _ = _
    rw [← hyv, Category.assoc]
    have hJproj : Jκ.hom ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
        ((rationalConfigurationOpen s).ι ≫ π E 1) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E κ))) c ≫ J.hom :=
      pullback.lift_snd _ _ _
    rw [hJproj, ← Category.assoc, hxE]
    rfl
  exact ⟨hY, namedBaseTransport_isAlgClosure B.symm Ω, namedBaseTransport_isAlgClosure Jκ Ω,
    hyu, hyv, hUcoef, hVcoef, hUx, hxE, hVx⟩

end AnabelianGeometry.WeightFiltration
