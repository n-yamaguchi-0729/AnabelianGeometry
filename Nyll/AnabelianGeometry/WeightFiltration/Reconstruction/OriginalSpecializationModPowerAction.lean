/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GenericMixedArithmeticLift
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction

/-! # The actual generic Frobenius is trivial modulo the chosen comparison power -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The finite splitting field that trivializes the original Galois action
modulo the comparison power also trivializes the full abelian action of the
literal original generic Frobenius path. -/
theorem originalFrobenius_abelianPowerAction_trivial_of_splitField
    (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K]
    [Algebra k K] [IsScalarTower k F K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    (m : TameGenericMarking k K f) (σ : Gal(K/F)) (N : ℕ) :
    let U := pullback (Spec.algebraMap k K) f
    let _b := pullback.snd (Spec.algebraMap k K) f
    let Ω := SeparableClosure X.functionField
    let _ : Algebra U.functionField Ω := m.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let q := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization (π₁ᵉᵗ(x))) N).range
    (∀ (τ : Gal(K/F)) a, q (geometricAbelianGaloisAction k K X f x (τ.restrictScalars k) a) = q a) →
    let B := coefficientBaseChangeIso k K f (σ.restrictScalars k)
    ∀ t : fiber (x ≫ B.hom) ≅ fiber x,
      let d := FullOuterEquiv.schemeIsoGroupEquiv x x B (pullbackFiberIso B.hom x ≪≫ t)
      ∀ a, q (TopologicalAbelianization.congr d a) = q a := by
  intro U b Ω hAlg x q hTriv B t d a
  let _ : IsSepClosure U.functionField Ω := m.geometricClosure
  let _ : Algebra k Ω := m.baseAlgebra
  let _ : Algebra K Ω := m.geometricAlgebra
  let _ : IsScalarTower k K Ω := m.coefficientTower
  have hBase : (x ≫ b) ≫ f = Spec.algebraMap k Ω :=
    (congrArg (· ≫ f) m.overOriginal).trans m.overBase
  have hAction := coefficientAbelianMap_of_alignedGenericPoint k K f
    x rfl m.overCoefficient hBase (m.aligned_overGeometricProjection k K f hBase)
    (σ.restrictScalars k) t a
  have hCompare : TopologicalAbelianization.congr d a = geometricAbelianMap x x B.hom t a := by
    obtain ⟨z, rfl⟩ := TopologicalAbelianization.surjective_mk (π₁ᵉᵗ(x)) a
    change TopologicalAbelianization.mk _ (d z) =
      TopologicalAbelianization.mk _ (t.conjAut (fundamentalGroupHom B.hom x z))
    apply congrArg (TopologicalAbelianization.mk (π₁ᵉᵗ(x)))
    change FullOuterEquiv.schemeIsoGroupEquiv x x B (pullbackFiberIso B.hom x ≪≫ t) z = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  have hLabel : (σ.restrictScalars k)⁻¹ = (σ⁻¹).restrictScalars k :=
    (map_inv (AlgEquiv.restrictScalarsHom k) σ).symm
  exact (congrArg q (hCompare.trans hAction)).trans
    ((congrArg (fun τ => q (geometricAbelianGaloisAction k K X f x τ a)) hLabel).trans
      (hTriv σ⁻¹ a))

end AnabelianGeometry.WeightFiltration
