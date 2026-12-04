/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GenericMixedArithmeticLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.FiniteComparisonField

/-! # The actual marked Frobenius acts trivially over the comparison field -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- A Frobenius chosen over the finite comparison field acts on the same
geometric abelianization that was used to select that field. The conclusion
uses the exact equivalence and path of the native specialization diagram. -/
theorem markedGenericFrobenius_congr_modPowers
    (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosed K] {X : Scheme}
    [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    (marking : TameGenericMarking k K f) (σ : Gal(K/E)) (N : ℕ) :
    let U := pullback (Spec.algebraMap k K) f
    let Ω := SeparableClosure X.functionField
    let _ : Algebra U.functionField Ω := marking.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let A := TopologicalAbelianization (Aut (fiber x))
    let q := QuotientGroup.mk' (powMonoidHom (α := A) N).range
    (∀ τ : Gal(K/E), ∀ z : A,
      q (geometricAbelianGaloisAction k K X f x (τ.restrictScalars k) z) = q z) →
    let F := coefficientBaseChangeIso k K f (σ.restrictScalars k)
    ∀ (t : fiber (x ≫ F.hom) ≅ fiber x),
      let d := FullOuterEquiv.schemeIsoGroupEquiv x x F (pullbackFiberIso F.hom x ≪≫ t)
      ∀ z : A, q (TopologicalAbelianization.congr d z) = q z := by
  intro U Ω hΩ x A q hFixed F t d z
  let _ : IsSepClosure U.functionField Ω := marking.geometricClosure
  let _ : Algebra k Ω := marking.baseAlgebra
  let _ : Algebra K Ω := marking.geometricAlgebra
  let _ : IsScalarTower k K Ω := marking.coefficientTower
  have hBase : (x ≫ pullback.snd (Spec.algebraMap k K) f) ≫ f = Spec.algebraMap k Ω :=
    (congrArg (· ≫ f) marking.overOriginal).trans marking.overBase
  have hAction : geometricAbelianMap x x F.hom t z =
      geometricAbelianGaloisAction k K X f x ((σ.restrictScalars k)⁻¹) z :=
    coefficientAbelianMap_of_alignedGenericPoint k K f x rfl marking.overCoefficient hBase
      (marking.aligned_overGeometricProjection k K f hBase) (σ.restrictScalars k) t z
  have hMap : TopologicalAbelianization.congr d z = geometricAbelianMap x x F.hom t z := by
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk (Aut (fiber x)) z
    change TopologicalAbelianization.mk _ (d w) =
      TopologicalAbelianization.mk _ (t.conjAut (fundamentalGroupHom F.hom x w))
    apply congrArg (TopologicalAbelianization.mk (Aut (fiber x)))
    change FullOuterEquiv.schemeIsoGroupEquiv x x F (pullbackFiberIso F.hom x ≪≫ t) w = _
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  rw [hMap, hAction]
  exact hFixed σ⁻¹ z

end AnabelianGeometry.WeightFiltration
