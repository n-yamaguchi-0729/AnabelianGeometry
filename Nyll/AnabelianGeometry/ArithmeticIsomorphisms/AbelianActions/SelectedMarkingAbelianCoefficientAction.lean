/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GenericMixedArithmeticLift
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction

/-! # The coefficient action at the selected arithmetic marking -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The actual coefficient map on full geometric abelianization at the
selected marking has the inverse of its original arithmetic label. -/
theorem geometricAbelianMap_of_tameGenericMarking
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    (m : TameGenericMarking k K f) :
    let U := pullback (Spec.algebraMap k K) f
    let Ω := SeparableClosure X.functionField
    let _ : Algebra U.functionField Ω := m.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    ∀ (σ : Gal(K/k)) (t : fiber (x ≫ (coefficientBaseChangeIso k K f σ).hom) ≅ fiber x) z,
      geometricAbelianMap x x (coefficientBaseChangeIso k K f σ).hom t z =
        geometricAbelianGaloisAction k K X f x σ⁻¹ z := by
  intro U Ω hAlg x σ t z
  let _ : IsSepClosure U.functionField Ω := m.geometricClosure
  let _ : Algebra K Ω := m.geometricAlgebra
  let _ : Algebra k Ω := m.baseAlgebra
  let _ : IsScalarTower k K Ω := m.coefficientTower
  have hbase : (x ≫ pullback.snd (Spec.algebraMap k K) f) ≫ f = Spec.algebraMap k Ω :=
    (congrArg (· ≫ f) m.overOriginal).trans m.overBase
  exact coefficientAbelianMap_of_alignedGenericPoint k K f x rfl m.overCoefficient hbase
    (m.aligned_overGeometricProjection k K f hbase) σ t z

end AnabelianGeometry.ArithmeticIsomorphisms
