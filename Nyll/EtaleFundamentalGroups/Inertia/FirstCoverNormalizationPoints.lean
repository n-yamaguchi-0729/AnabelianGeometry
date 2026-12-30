/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointAction
public import Nyll.ProCGroups.FiniteGroups.Actions.KernelOrbitAction
public import Nyll.ProCGroups.Abelian.FirstQuotientDecompositionInertia
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisSurjectivity
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison

/-!
# Actual normalization points in the original first arithmetic cover

The point set is the quotient of the original absolute-normalization points
by the kernel of the original generic Galois map to the first arithmetic
quotient. Its action, base-point map, and decomposition stabilizers are
constructed from the original maps. In particular the stabilizer formula
uses the same field-source decomposition image as the native inertia
comparisons, with no coset model assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale SchemeTheory
open ProCGroups ProCGroups.Abelian

namespace EtaleFundamentalGroups.Inertia

universe u v

variable {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j] (Ω : Type u) [Field Ω]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)

/-- The same original generic Galois map followed by the original first quotient. -/
def firstNormalizationGaloisMap :
    Gal(Ω/U.functionField) →* ArithmeticFirstQuotient π.toMonoidHom.ker :=
  (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom.comp
    (absoluteGenericGaloisToFundamentalGroup U Ω)

/-- The actual generic first map is surjective. -/
theorem firstNormalizationGaloisMap_surjective :
    Function.Surjective (firstNormalizationGaloisMap Ω π) :=
  (QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker)).comp
    (absoluteGenericGaloisToFundamentalGroup_surjective U Ω)

/-- Original absolute-normalization points modulo the exact kernel of the
original first arithmetic quotient map. -/
def FirstCoverNormalizationPoint : Type u :=
  let _ := openGenericNormalizationPointAction j Ω
  KernelOrbit (firstNormalizationGaloisMap Ω π)
    (U.genericExtensionMorphism Ω ≫ j).normalization

/-- Projection of an original absolute-normalization point. -/
def firstCoverNormalizationPointMk
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    FirstCoverNormalizationPoint j Ω π :=
  let _ := openGenericNormalizationPointAction j Ω
  Quotient.mk _ z

/-- The original first arithmetic quotient acts on these actual point orbits. -/
instance firstCoverNormalizationPointAction :
    MulAction (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (FirstCoverNormalizationPoint j Ω π) :=
  let _ := openGenericNormalizationPointAction j Ω
  kernelOrbitAction (firstNormalizationGaloisMap Ω π)
    (U.genericExtensionMorphism Ω ≫ j).normalization
    (firstNormalizationGaloisMap_surjective Ω π)

omit [IsIntegral X] in
/-- On each original representative, the quotient action is the original
normalization action of that same generic Galois element. -/
theorem firstCoverNormalizationPointAction_mk
    (σ : Gal(Ω/U.functionField))
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    firstNormalizationGaloisMap Ω π σ • firstCoverNormalizationPointMk j Ω π z =
      firstCoverNormalizationPointMk j Ω π
        (openGenericNormalizationEndomorphism j Ω σ⁻¹ z) := by
  let _ := openGenericNormalizationPointAction j Ω
  exact kernelOrbitAction_mk (firstNormalizationGaloisMap Ω π)
    (U.genericExtensionMorphism Ω ≫ j).normalization
    (firstNormalizationGaloisMap_surjective Ω π) σ z

/-- The actual point orbits retain their original point on the base scheme. -/
def firstCoverNormalizationBase : FirstCoverNormalizationPoint j Ω π → X :=
  let _ := openGenericNormalizationPointAction j Ω
  kernelOrbitBase (firstNormalizationGaloisMap Ω π)
    (U.genericExtensionMorphism Ω ≫ j).normalization
    (U.genericExtensionMorphism Ω ≫ j).fromNormalization
    (openGenericNormalizationPointAction_base j Ω)

omit [IsIntegral X] [IsNormalIntegral U] [IsSepClosed Ω] in
/-- Passing to the first cover does not change the base point of a representative. -/
theorem firstCoverNormalizationBase_mk
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    firstCoverNormalizationBase j Ω π (firstCoverNormalizationPointMk j Ω π z) =
      (U.genericExtensionMorphism Ω ≫ j).fromNormalization z := rfl

omit [IsIntegral X] in
/-- The original first-cover action keeps the original point of the base
curve, as does the absolute-normalization action from which it descends. -/
theorem firstCoverNormalizationBase_smul
    (γ : ArithmeticFirstQuotient π.toMonoidHom.ker)
    (x : FirstCoverNormalizationPoint j Ω π) :
    firstCoverNormalizationBase j Ω π (γ • x) =
      firstCoverNormalizationBase j Ω π x := by
  obtain ⟨σ, rfl⟩ := firstNormalizationGaloisMap_surjective Ω π γ
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  have h := firstCoverNormalizationPointAction_mk j Ω π σ z
  exact (congrArg (firstCoverNormalizationBase j Ω π) h).trans
    (openGenericNormalizationPointAction_base j Ω σ z)

/-- Orbits of the original absolute-normalization points under the full
geometric kernel. The arithmetic label is the original one, so this keeps
the residue-field embedding that an arithmetic base point alone forgets. -/
def GeometricNormalizationOrbit : Type u :=
  let _ := openGenericNormalizationPointAction j Ω
  KernelOrbit
    ((arithmeticFirstProjection π).toMonoidHom.comp (firstNormalizationGaloisMap Ω π))
    (U.genericExtensionMorphism Ω ≫ j).normalization

/-- Forgetting the first geometric abelian cover retains the actual
geometric orbit of the same original normalization point. -/
def firstCoverGeometricNormalizationOrbit :
    FirstCoverNormalizationPoint j Ω π → GeometricNormalizationOrbit j Ω π :=
  let _ := openGenericNormalizationPointAction j Ω
  kernelOrbitMap (firstNormalizationGaloisMap Ω π)
    (U.genericExtensionMorphism Ω ≫ j).normalization
    (arithmeticFirstProjection π).toMonoidHom

omit [IsIntegral X] [IsNormalIntegral U] [IsSepClosed Ω] in
/-- Both orbit maps use the same original representative. -/
theorem firstCoverGeometricNormalizationOrbit_mk
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    firstCoverGeometricNormalizationOrbit j Ω π (firstCoverNormalizationPointMk j Ω π z) =
      let _ := openGenericNormalizationPointAction j Ω
      (Quotient.mk _ z : GeometricNormalizationOrbit j Ω π) := rfl

omit [IsIntegral X] in
/-- Equality over the geometric orbit gives a displacement in the actual
geometric kernel, including at nonrational closed points. -/
theorem firstCoverGeometricNormalizationOrbit_eq_iff
    (x y : FirstCoverNormalizationPoint j Ω π) :
    firstCoverGeometricNormalizationOrbit j Ω π x =
        firstCoverGeometricNormalizationOrbit j Ω π y ↔
      ∃ a : (arithmeticFirstProjection π).toMonoidHom.ker,
        (a : ArithmeticFirstQuotient π.toMonoidHom.ker) • x = y := by
  let _ := openGenericNormalizationPointAction j Ω
  exact kernelOrbitMap_eq_iff (firstNormalizationGaloisMap Ω π)
    (U.genericExtensionMorphism Ω ≫ j).normalization
    (arithmeticFirstProjection π).toMonoidHom
    (firstNormalizationGaloisMap_surjective Ω π) x y

omit [IsIntegral X] in
/-- The genuine point stabilizer is exactly the image of the original
absolute-normalization stabilizer. -/
theorem firstCoverNormalizationPoint_stabilizer
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    let _ := openGenericNormalizationPointAction j Ω
    MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z) =
      (MulAction.stabilizer Gal(Ω/U.functionField) z).map
        (firstNormalizationGaloisMap Ω π) := by
  intro action
  exact kernelOrbitAction_stabilizer (firstNormalizationGaloisMap Ω π)
    (U.genericExtensionMorphism Ω ≫ j).normalization
    (firstNormalizationGaloisMap_surjective Ω π) z

/-- In an original affine chart, the actual first-cover stabilizer is the
literal native decomposition image through the original field-source map. -/
theorem firstCoverNormalizationPoint_stabilizer_chart
    (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V] :
    let : Algebra Γ(X, V) U.functionField :=
      j.functionFieldAlgebraOfIsOpenImmersionAffine V
    let : IsFractionRing Γ(X, V) U.functionField :=
      j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
    let : Algebra X.functionField Ω :=
      ((algebraMap U.functionField Ω).comp
        j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
    let : Algebra Γ(X, V) Ω := X.affineExtensionAlgebra V Ω
    let : IsScalarTower Γ(X, V) U.functionField Ω :=
      j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
    ∀ Q : PrimeSpectrum (normalizationCommAlgCat Γ(X, V) Ω),
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π (openGenericNormalizationChart j Ω V hV Q)) =
      (((arithmeticFirstMk π.toMonoidHom.ker).comp
        (fieldSourceAbsoluteGaloisHom U.functionField Ω
          (U.fromSpecStalk (genericPoint U)))).toMonoidHom.comp
        (normalizationDecompositionInclusion Γ(X, V) U.functionField Ω Q.asIdeal)).range := by
  intro instAF instFrac instXΩ instAΩ instTower Q
  let _ := openGenericNormalizationPointAction j Ω
  rw [firstCoverNormalizationPoint_stabilizer,
    openGenericNormalizationPointAction_stabilizer]
  ext p
  constructor
  · rintro ⟨σ, ⟨d, rfl⟩, rfl⟩
    refine ⟨d, ?_⟩
    exact congrArg (arithmeticFirstMk π.toMonoidHom.ker)
      (DFunLike.congr_fun
        (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω)
        (normalizationDecompositionInclusion Γ(X, V) U.functionField Ω Q.asIdeal d)).symm
  · rintro ⟨d, rfl⟩
    refine ⟨normalizationDecompositionInclusion Γ(X, V) U.functionField Ω Q.asIdeal d,
      ⟨d, rfl⟩, ?_⟩
    exact congrArg (arithmeticFirstMk π.toMonoidHom.ker)
      (DFunLike.congr_fun
        (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω)
        (normalizationDecompositionInclusion Γ(X, V) U.functionField Ω Q.asIdeal d))

end EtaleFundamentalGroups.Inertia
