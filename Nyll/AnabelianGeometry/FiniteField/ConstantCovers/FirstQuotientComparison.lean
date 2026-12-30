/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFullAbelianization
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison

/-! # The first arithmetic quotient of a constant cover -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

open CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory

open AnabelianGeometry.ArithmeticIsomorphisms

section NativeTameConstantCover

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

attribute [local instance] Inertia.placeBaseAmbientAlgebra Inertia.placeBaseAmbientTower
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (c : X ⟶ Spec (.of k)) (j : U ⟶ X) [GeometricallyConnected (j ≫ c)]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω] [IsSepClosed Ω]

local notation "fC" => j ≫ c

local notation "WC" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale U) (pullback fC)
  (originalConstantFieldCover k E)

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "xC" => U.genericExtensionMorphism Ω

local notation "xE" => arithmeticConstantFieldLift k E κ fC xC

local notation "iE" => pointedFundamentalGroupHom
  (CategoryTheory.Comma.hom (MorphismProperty.Comma.toComma WC)) xE xC
  (arithmeticConstantFieldLift_comp k E κ fC xC)

local notation "πC" => arithmeticFundamentalGroupHom k κ fC xC

local notation "πtC" => tameArithmeticProjection k κ c j xC

local notation "GC" => nativeConstantCoverFixingGroup k κ E

local notation "IC" => constantCoverGroupEquivArithmeticPreimage k κ E fC xC GC rfl

local notation "TC" => π₁ᵗ(cE, jE, xE)

local notation "HC" => arithmeticPreimage πtC GC

variable [IsSepClosure U.functionField Ω]

variable [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ]
  [FiniteDimensional k E] [IsIntegral X] [IsNormalIntegral X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
  [IsOpenImmersion j]

variable [IsAlgClosure E κ] [IsSepClosure E κ]

section NativeMarkedQuotients

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

attribute [local instance] arithmeticPreimage_compactSpace restrictedGeometric_compactSpace

local notation "πE" => tameArithmeticProjection E κ cE jE xE

local notation "I" => constantCoverTameEquivArithmeticPreimage k κ E c j Ω

local notation "D" => Subgroup.subgroupOf
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πtC)) (OpenSubgroup.toSubgroup HC)

attribute [local instance] constantCoverTameGeometricKernel_compactSpace

/-- The actual constant cover's entire first quotient is the preimage in
the original first quotient, with the original native inclusion. -/
noncomputable def constantCoverTameFirstQuotientEquiv :
    ArithmeticFirstQuotient (πE).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticFirstProjection πtC) GC :=
  (arithmeticFirstCongr (πE).toMonoidHom.ker D I
    (constantCoverTameEquivArithmeticPreimage_geometricKernel k κ E c j Ω)).trans
      (arithmeticFirstRestrictionEquiv πtC GC)

/-- The first comparison uses the same original native tame element. -/
theorem constantCoverTameFirstQuotientEquiv_apply_mk (z : TC) :
    constantCoverTameFirstQuotientEquiv k κ E c j Ω
        (arithmeticFirstMk (πE).toMonoidHom.ker z) =
      arithmeticPreimageFirstMap πtC GC (I z) := rfl

/-- The original abelian comparison and the native first comparison agree
on every first-quotient element, so neither map can introduce a new choice. -/
theorem constantCoverTameFirstQuotientEquiv_toAbelianization
    (q : ArithmeticFirstQuotient (πE).toMonoidHom.ker) :
    arithmeticPreimageFirstAbelianizationEquiv πtC GC
        (TopologicalAbelianization.congr I
          (arithmeticFirstToAbelianization (πE).toMonoidHom.ker q)) =
      TopologicalAbelianization.mk
        (arithmeticPreimage (arithmeticFirstProjection πtC) GC)
        (constantCoverTameFirstQuotientEquiv k κ E c j Ω q) := by
  obtain ⟨z, rfl⟩ :=
    QuotientGroup.mk'_surjective (arithmeticFirstKernel (πE).toMonoidHom.ker) q
  change arithmeticPreimageFirstAbelianizationEquiv πtC GC
    (TopologicalAbelianization.congr I (TopologicalAbelianization.mk TC z)) = _
  exact Eq.trans
    (congrArg (arithmeticPreimageFirstAbelianizationEquiv πtC GC)
      (TopologicalAbelianization.congr_apply_mk I z))
    (Eq.trans (arithmeticPreimageFirstAbelianizationEquiv_apply_mk πtC GC (I z))
      (Eq.symm (congrArg
        (TopologicalAbelianization.mk
          (arithmeticPreimage (arithmeticFirstProjection πtC) GC))
        (constantCoverTameFirstQuotientEquiv_apply_mk k κ E c j Ω z))))

/-- The native first and mixed comparisons use the same full first projection. -/
theorem constantCoverTameMixedQuotientEquiv_firstProjection (sigma : Set ℕ)
    (z : ArithmeticQuotient sigma (πE).toMonoidHom.ker) :
    (constantCoverTameFirstQuotientEquiv k κ E c j Ω
        (firstProjection (πE).toMonoidHom.ker sigma z)).val =
      firstProjection (πtC).toMonoidHom.ker sigma
        (constantCoverTameMixedQuotientEquiv k κ E c j Ω sigma z).val := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma (πE).toMonoidHom.ker) z
  rfl

end NativeMarkedQuotients

end NativeTameConstantCover

end EtaleFundamentalGroups.Tame
