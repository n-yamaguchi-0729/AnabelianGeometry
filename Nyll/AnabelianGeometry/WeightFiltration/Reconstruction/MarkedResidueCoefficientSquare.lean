/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueArithmeticCoefficientLabel

/-! # The literal arithmetic label at the marked closed geometric generic point -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AnabelianGeometry.WeightFiltration
open AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

/-- The closed model receives the exact inverse arithmetic label at the actual
point chosen by the original tame generic marking. -/
theorem exists_residue_tameArithmeticLift_of_markedCoefficientSquare
    (k K : Type) [Field k] [Field K] [Algebra k K]
    [IsAlgClosure k K] [IsSepClosure k K] [IsSepClosed K]
    {C X U : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (i : X ⟶ C) [IsOpenImmersion i] :
    let f := i ≫ c
    let β := Spec.algebraMap k K
    let V := pullback β f
    let v := pullback.snd β f
    ∀ [IsIntegral V] (J : U ≅ V) (M : TameGenericMarking k K f),
    let Ω := SeparableClosure X.functionField
    let _ : Algebra V.functionField Ω := M.fieldAlgebra
    ∀ (x : Spec (.of Ω) ⟶ U),
    let y := x ≫ J.hom
    y = (V : Scheme).genericExtensionMorphism Ω →
    ∀ (σ : Gal(K/k)) (A : U ≅ U),
    let θ := (coefficientBaseChangeIso k K f σ).hom
    A.hom ≫ J.hom = J.hom ≫ θ →
    ∀ t : fiber (x ≫ A.hom) ≅ fiber x,
    let π := tameArithmeticProjection k K c i (y ≫ v)
    let q := tameProjection c i (y ≫ v)
    let g := q.comp ((fundamentalGroupHom v y).comp (fundamentalGroupHom J.hom x))
    ∃ z : π₁ᵗ(c, i, y ≫ v), π z = σ⁻¹ ∧
      ∀ a : π₁ᵉᵗ(x), g (t.conjAut (fundamentalGroupHom A.hom x a)) =
        z * g a * z⁻¹ := by
  intro f β V v hV J M Ω hField x y hy σ A θ hSquare t π q g
  let : Algebra k Ω := M.baseAlgebra
  let : Algebra K Ω := M.geometricAlgebra
  let : IsScalarTower k K Ω := M.coefficientTower
  let : IsSepClosure V.functionField Ω := M.geometricClosure
  have hcoef : y ≫ pullback.fst β f = ξ K Ω := by
    rw [hy]
    exact M.overCoefficient
  have hbase : (y ≫ v) ≫ f = ξ k Ω := by
    rw [hy, M.overOriginal]
    exact M.overBase
  obtain ⟨z, hz, hAction⟩ :=
    exists_residue_tameArithmeticLift_of_coefficientSquare_conjugateLabel k K c i
      J x hy hcoef hbase σ A hSquare t
  have hδ : sharedKummerArithmeticLabel k K Ω = 1 :=
    TameGenericMarking.sharedCoefficientLabel_eq_one k K f M
  refine ⟨z, hz.trans ?_, hAction⟩
  rw [hδ, one_mul, inv_one, mul_one]

end EtaleFundamentalGroups.Tame
