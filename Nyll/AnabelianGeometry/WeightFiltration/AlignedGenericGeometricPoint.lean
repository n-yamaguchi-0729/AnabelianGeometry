/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.SeparableArithmeticAlignedCoefficient
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedConstantGenericAmbient

/-! # The geometric generic point with the original arithmetic labels -/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

/-- Fix the geometric generic point by first choosing the coefficient embedding
which realizes the original arithmetic comparison. Its actual function field
then embeds into the same separable ambient field. -/
theorem exists_alignedGenericGeometricPoint
    (k κ Ω : Type u) [Field k] [Field κ] [Field Ω] [Algebra k κ] [IsSepClosure k κ]
    [IsSepClosed κ] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]
    [IsIntegral (Limits.pullback (Spec.algebraMap k κ) f : Scheme.{u})] :
    let x := X.genericExtensionMorphism Ω
    let Xg : Scheme.{u} := Limits.pullback (Spec.algebraMap k κ) f
    let p : Xg ⟶ X := Limits.pullback.snd (Spec.algebraMap k κ) f
    let _AkΩ : Algebra k Ω := (Spec.preimage (x ≫ f)).hom.toAlgebra
    ∃ a : κ →ₐ[k] Ω,
      let _AκΩ : Algebra κ Ω := a.toRingHom.toAlgebra
      let _tower : IsScalarTower k κ Ω :=
        IsScalarTower.of_algebraMap_eq (fun t => (a.commutes t).symm)
      let hbase : x ≫ f = ξ k Ω := (Spec.map_preimage (x ≫ f)).symm
      (fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
        ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm) ∧
      ∃ (xg : Spec (.of Ω) ⟶ Xg) (hp : DenseRange p) (b : Xg.functionField →+* Ω),
        let _AgΩ : Algebra Xg.functionField Ω := b.toAlgebra
        let _AFg : Algebra X.functionField Xg.functionField := (p.denseFieldMap hp).toAlgebra
        Xg.genericExtensionMorphism Ω = xg ∧ IsSepClosure Xg.functionField Ω ∧
          IsScalarTower X.functionField Xg.functionField Ω ∧
          xg ≫ p = x ∧ xg ≫ Limits.pullback.fst (Spec.algebraMap k κ) f = ξ κ Ω := by
  intro x Xg p _AkΩ
  obtain ⟨a, ha⟩ := exists_arithmeticAlignedCoefficientEmbedding_of_isSepClosed k κ Ω f x
  refine ⟨a, ?_⟩
  intro _AκΩ _tower hbase
  refine ⟨ha.1, ?_⟩
  let φ := Spec.algebraMap k κ
  have hcomp : ξ κ Ω ≫ φ = x ≫ f :=
    (fieldGeometricPoint_comp k κ Ω).trans hbase.symm
  let xg : Spec (.of Ω) ⟶ Xg := Limits.pullback.lift (ξ κ Ω) x hcomp
  have hx : xg ≫ p = x := Limits.pullback.lift_snd _ _ _
  have hκ : xg ≫ Limits.pullback.fst φ f = ξ κ Ω := Limits.pullback.lift_fst _ _ _
  let : IsIntegralHom φ := algebraicCoefficient_specMap_isIntegral k κ
  let : IsIntegralHom p := inferInstanceAs (IsIntegralHom (Limits.pullback.snd φ f))
  obtain ⟨hp, b, hb, htower, hsep⟩ :=
    exists_separableGenericPointAlgebra_of_integral p xg hx
  exact ⟨xg, hp, b, hb, hsep, htower, hx, hκ⟩

end AnabelianGeometry.WeightFiltration
