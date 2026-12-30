/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.AffineNormalizationStalkDecomposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk

/-!
# The full arithmetic image at an actual rational first-cover point

The same normalization point supplies a prime in the literal rational
stalk. The full local decomposition sequence lifts each specified
constant automorphism in that prime. Its image is the original point
stabilizer, so this supplies the exact arithmetic label in the original
first quotient without changing its geometric point or constant marking.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups ProCGroups.Abelian SchemeTheory TopologicalSpace
open NeronModelInfra

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationInertiaImageAction normalizationCommAlgGaloisAction

attribute [local instance] AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- The original rational normalization point supplies one literal
stalk prime, its exact first-cover decomposition image, its full inertia
intersection, and all original arithmetic lifts. The same prime and all
original coefficient maps are retained in these conclusions. -/
theorem exists_rationalFirstCover_stalkPrime_arithmetic_data
    (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
    [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k)) (j : U ⟶ C) [IsOpenImmersion j]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ c = 𝟙 _)
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
      P (IsLocalRing.closedPoint k)) :
    let v := P (IsLocalRing.closedPoint k)
    let A := C.presheaf.stalk v
    let : Algebra A U.functionField :=
      genericFieldSourceStalkAlgebra (U.fromSpecStalk (genericPoint U) ≫ j) v
    let : IsFractionRing A U.functionField :=
      genericFieldSourceStalk_isFractionRing (U.fromSpecStalk (genericPoint U) ≫ j) v
    let : Algebra A Ω := ((algebraMap U.functionField Ω).comp
      (algebraMap A U.functionField)).toAlgebra
    let : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    let q := (arithmeticFirstMk π.toMonoidHom.ker).comp
      (fieldSourceAbsoluteGaloisHom U.functionField Ω (U.fromSpecStalk (genericPoint U)))
    ∃ Q : Ideal (normalizationCommAlgCat A Ω), Q.IsMaximal ∧
      D = (q.toMonoidHom.comp
        (normalizationDecompositionInclusion A U.functionField Ω Q)).range ∧
      D ⊓ (arithmeticFirstProjection π).toMonoidHom.ker =
        (Q.inertia Gal(Ω/U.functionField)).map q.toMonoidHom ∧
      ∀ γ : Gal(κ/k), ∃ d : D, arithmeticFirstProjection π d.val = γ := by
  intro v A instAF fraction instAΩ tower π D q
  let F := U.functionField
  let : Algebra k F := stalkAlgebra (j ≫ c) (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  let g := U.fromSpecStalk (genericPoint U)
  have hgbase : (g ≫ j) ≫ c = ξ k F := by
    rw [Category.assoc]
    exact fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (j ≫ c) (genericPoint U)
  let : Algebra k A := stalkAlgebra c v
  have hlocal := firstCoverNormalizationPoint_exists_stalkPrime (𝟙 C) j Ω π
  obtain ⟨Q, hQ, hD⟩ := hlocal z v hz
  have hD' : D = (q.toMonoidHom.comp
      (normalizationDecompositionInclusion A F Ω Q)).range := hD
  have : Q.IsMaximal := hQ
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed v
  have : IsScalarTower k A F := genericFieldSourceStalk_isScalarTower (g ≫ j) v c hgbase
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k F Ω, IsScalarTower.algebraMap_eq k A F,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom c P hP
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker c P hP
  have hxi : (ξ F Ω ≫ g) ≫ (j ≫ c) = ξ k Ω := by
    rw [Category.assoc, ← Category.assoc g j c, hgbase, fieldGeometricPoint_comp k F Ω]
  refine ⟨Q, hQ, hD', ?_, ?_⟩
  · apply (congrArg
      (fun H : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) =>
        H ⊓ (arithmeticFirstProjection π).toMonoidHom.ker) hD').trans
    exact normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
      k A F κ Ω Q r hr (j ≫ c) g hxi
      (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom
      (arithmeticFirstProjection π).toMonoidHom rfl
  · intro γ
    obtain ⟨δ, hδ, hlabel⟩ :=
      (normalLocal_arithmetic_decomposition_image_data k A F κ Ω Q r hr
        (j ≫ c) g hxi).2.2 γ
    refine ⟨⟨arithmeticFirstMk π.toMonoidHom.ker δ, ?_⟩, hlabel⟩
    apply (congrArg
      (fun H : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) =>
        arithmeticFirstMk π.toMonoidHom.ker δ ∈ H) hD').mpr
    obtain ⟨δ₀, hδ₀⟩ := hδ
    exact ⟨δ₀, congrArg (arithmeticFirstMk π.toMonoidHom.ker) hδ₀⟩

/-- Every constant automorphism lifts in the stabilizer of the specified
original first-cover point over a rational point of the normal base. -/
theorem firstCoverNormalizationPoint_exists_arithmetic_lift_of_rational
    (k κ Ω : Type u) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
    [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k)) (j : U ⟶ C) [IsOpenImmersion j]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ c = 𝟙 _)
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
      P (IsLocalRing.closedPoint k)) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    ∀ γ : Gal(κ/k), ∃ d : D, arithmeticFirstProjection π d.val = γ := by
  obtain ⟨_, _, _, _, h⟩ :=
    exists_rationalFirstCover_stalkPrime_arithmetic_data k κ Ω c j P hP z hz
  exact h

end EtaleFundamentalGroups.Inertia
