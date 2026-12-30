module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedFiniteModelPoints
public import Nyll.AnabelianGeometry.WeightFiltration.SharedOriginalGeometricPoint

/-!
# Changing the finite model at the same original geometric point

The actual finite-model generic points use the already aligned coefficient
embedding. Their two original projections identify the resulting geometric
point and ambient algebra with the prescribed original ones.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve

namespace AnabelianGeometry.WeightFiltration

/-- At fixed original arithmetic and coefficient points, a new finite
rational model preserves the original geometric point and its actual
ambient algebra. Its native finite and rational projections match exactly. -/
theorem exists_aligned_finiteModel_points_same_original
    (k E κ Ω : Type) [Field k] [Field E] [Field κ] [Field Ω] [Infinite E]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    [IsSepClosed κ] [IsSepClosure k κ] [Algebra.IsAlgebraic E κ]
    [IsAlgClosed Ω] [IsSepClosed Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [Algebra X.functionField Ω] [IsAlgClosure X.functionField Ω]
    [IsIntegral (pullback (specMap k E) f)]
    [IsIntegral (pullback (specMap E κ) (pullback.fst (specMap k E) f))]
    [IsIntegral (pullback (specMap k κ) f)]
    [AU : Algebra (pullback (specMap k κ) f : Scheme).functionField Ω]
    (hbase : X.genericExtensionMorphism Ω ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (X.genericExtensionMorphism Ω ≫ f) (ξ k κ)).some).symm)
    (s : Finset (Projectivization E (E × E)))
    (J : pullback (specMap k E) f ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) = pullback.fst (specMap k E) f) :
    let c := pullback.fst (specMap k E) f
    let Y := pullback (specMap E κ) c
    let U := pullback (specMap k κ) f
    let V := originalFieldGeometricScheme E κ s
    let Jκ := rationalModelGeometricIso k E κ f s J hJ
    let T := geometricConstantCoverIso k E κ f
    let B := T.symm ≪≫ Jκ
    let u := U.genericExtensionMorphism Ω
    let u₀ := u ≫ pullback.snd (specMap k κ) f
    u ≫ pullback.fst (specMap k κ) f = ξ κ Ω → u₀ = X.genericExtensionMorphism Ω →
    ∃ a : Y.functionField →+* Ω,
      let _AY : Algebra Y.functionField Ω := a.toAlgebra
      let _AV : Algebra V.functionField Ω := namedBaseTransportAmbientAlgebra Jκ Ω
      let y := Y.genericExtensionMorphism Ω
      let v := V.genericExtensionMorphism Ω
      IsAlgClosure Y.functionField Ω ∧ IsAlgClosure V.functionField Ω ∧
      namedBaseTransportAmbientAlgebra B.symm Ω = AU ∧
      y ≫ T.hom = u ∧ y ≫ Jκ.hom = v ∧ u ≫ B.hom = v ∧
      v ≫ pullback.fst (specMap E κ) ((rationalConfigurationOpen s).ι ≫ π E 1) = ξ κ Ω ∧
      y ≫ pullback.snd (specMap E κ) c = arithmeticConstantFieldLift k E κ f u₀ ∧
      arithmeticConstantFieldLift k E κ f u₀ ≫ J.hom =
        rationalConfigurationArithmeticBasePoint E κ s Ω := by
  intro c Y U V Jκ T B u u₀ hu hux
  obtain ⟨a, ha⟩ := exists_aligned_finiteModel_points k E κ Ω f hbase halign s J hJ
  refine ⟨a, ?_⟩
  intro AY AV y v
  obtain ⟨hY, _hU, hV, hyu', hyv, hu', hv, hux', hyE, hJx⟩ := ha
  let AU' : Algebra U.functionField Ω := namedBaseTransportAmbientAlgebra B.symm Ω
  obtain ⟨heu, hA⟩ := genericExtensionMorphism_ambientAlgebra_eq_of_pullback_projections
    (specMap k κ) f Ω AU' AU (ξ κ Ω) (X.genericExtensionMorphism Ω) hu' hu hux' hux
  have hyu : y ≫ T.hom = u := hyu'.trans heu
  have hTB : T.hom ≫ B.hom = Jκ.hom := by
    change T.hom ≫ T.inv ≫ Jκ.hom = Jκ.hom
    exact T.hom_inv_id_assoc _
  have huv : u ≫ B.hom = v :=
    (congrArg (· ≫ B.hom) hyu.symm).trans
      ((Category.assoc y T.hom B.hom).trans ((congrArg (y ≫ ·) hTB).trans hyv))
  have hxE : arithmeticConstantFieldLift k E κ f u₀ =
      arithmeticConstantFieldLift k E κ f (X.genericExtensionMorphism Ω) :=
    congrArg (arithmeticConstantFieldLift k E κ f) hux
  exact ⟨hY, hV, hA, hyu, hyv, huv, hv, hyE.trans hxE.symm,
    (congrArg (· ≫ J.hom) hxE).trans hJx.symm⟩

end AnabelianGeometry.WeightFiltration
