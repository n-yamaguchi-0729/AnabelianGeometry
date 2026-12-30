/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.FirstQuotientComparison

/-! # Arithmetic labels of the actual first quotient of a constant cover -/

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

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "xC" => U.genericExtensionMorphism Ω

local notation "xE" => arithmeticConstantFieldLift k E κ fC xC

local notation "πtC" => tameArithmeticProjection k κ c j xC

local notation "GC" => nativeConstantCoverFixingGroup k κ E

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

attribute [local instance] constantCoverTameGeometricKernel_compactSpace

/-- The actual first-quotient comparison preserves the reparametrized
arithmetic labels of the native constant cover. -/
theorem constantCoverTameFirstQuotientEquiv_arithmetic
    (q : ArithmeticFirstQuotient (πE).toMonoidHom.ker) :
    reparametrizedArithmetic (arithmeticFirstProjection πtC) GC
        (KummerTheory.fixingSubgroupContinuousEquiv E)
        (constantCoverTameFirstQuotientEquiv k κ E c j Ω q) =
      arithmeticFirstProjection πE q := by
  obtain ⟨z, rfl⟩ :=
    QuotientGroup.mk'_surjective (arithmeticFirstKernel (πE).toMonoidHom.ker) q
  let q := reparametrizedArithmetic (arithmeticFirstProjection πtC) GC
    (KummerTheory.fixingSubgroupContinuousEquiv E)
  have hfirst := constantCoverTameFirstQuotientEquiv_apply_mk k κ E c j Ω z
  have h : restrictedArithmetic (arithmeticFirstProjection πtC) GC
        (arithmeticPreimageFirstMap πtC GC (I z)) = restrictedArithmetic πtC GC (I z) := by
    apply Subtype.ext
    exact arithmeticFirstProjection_apply_mk πtC (I z).val
  exact (congrArg q hfirst).trans
    ((congrArg (KummerTheory.fixingSubgroupContinuousEquiv E) h).trans
      ((constantCoverTameEquivArithmeticPreimage_arithmetic k κ E c j Ω z).trans
        (arithmeticFirstProjection_apply_mk πE z).symm))

end NativeMarkedQuotients

end NativeTameConstantCover

end EtaleFundamentalGroups.Tame
