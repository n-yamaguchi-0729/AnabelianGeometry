/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameAbelianRayComparison
public import Nyll.AnabelianGeometry.FiniteField.PointSections.RationalPointSectionClass
/-! # The native Ray class label of a rational-point section -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

open CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory

open AnabelianGeometry.ArithmeticIsomorphisms

section NativeTameConstantCover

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


attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve

open LocalClassFieldTheory ProCGroups.Abelian

local notation "KE" => AlgebraicGeometry.Scheme.functionField
  (CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma WC))
local notation "πE" => tameArithmeticProjection E κ cE jE xE

omit [IsSepClosure k κ] in
/-- Under the native Ray comparison the abelianized Frobenius value of the
literal first section of a rational point is its Ray class Frobenius. -/
theorem constantCoverRationalPointFirstSection_frobenius :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    let _ : Fintype E := Fintype.ofFinite E
    ∀ (P : {P : Spec (.of E) ⟶ (WC).left // P ≫ (jE ≫ cE) = 𝟙 _})
      (t : fiber (ξ E κ ≫ P.val) ≅ fiber xE),
      arithmeticFirstToAbelianization (πE).toMonoidHom.ker
        ((rationalPointFirstSection E κ cE jE xE P.val P.property t).hom
          ⟨FiniteField.frobeniusAlgEquivOfAlgebraic E κ, trivial⟩) =
        constantCoverRayTameAbelianEquiv k κ E c j Ω
          (rationalPointRayFrobenius cE jE P) := by
  intro finiteE coefficient rational tower functionField principal finitePoints P t
  let D := (πE).toMonoidHom.ker
  let γ : (⊤ : OpenSubgroup Gal(κ/E)) := ⟨FiniteField.frobeniusAlgEquivOfAlgebraic E κ, trivial⟩
  let g : TC := tameProjection cE jE xE (repointedFieldPointGaloisHom E κ P.val xE t γ.val)
  calc
    _ = arithmeticFirstToAbelianization D (arithmeticFirstMk D g) :=
      congrArg (arithmeticFirstToAbelianization D)
        (rationalPointFirstSection_apply E κ cE jE xE P.val P.property t γ)
    _ = TopologicalAbelianization.mk TC g := arithmeticFirstToAbelianization_apply_mk D g
    _ = _ := (constantCoverRayTameAbelianEquiv_rationalPoint k κ E c j Ω P t).symm

end NativeTameConstantCover

end EtaleFundamentalGroups.Tame
