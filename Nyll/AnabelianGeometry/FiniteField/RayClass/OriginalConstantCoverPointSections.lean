/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFirstQuotientArithmetic
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.SectionClassReparametrization
public import Nyll.AnabelianGeometry.FiniteField.PointSections.RationalPointSectionClass
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionClassTransport
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel

/-! # Point sections under inclusion of the original constant covers -/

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

local notation "iE" => pointedFundamentalGroupHom
  (CategoryTheory.Limits.pullback.snd (Spec.algebraMap k E) fC) xE xC
  (arithmeticConstantFieldLift_comp k E κ fC xC)

local notation "πtC" => tameArithmeticProjection k κ c j xC

local notation "GC" => nativeConstantCoverFixingGroup k κ E

variable [IsSepClosure U.functionField Ω]

variable [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ]
  [FiniteDimensional k E] [IsIntegral X] [IsNormalIntegral X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
  [IsOpenImmersion j]

variable [IsAlgClosure E κ] [IsSepClosure E κ]

open ProCGroups.Abelian AlgebraicGeometry.GeneralizedJacobian
open AnabelianGeometry.FiniteField

local instance finiteConstantIntermediateField (L : IntermediateField k κ)
    [FiniteDimensional k L] : Finite L := Module.finite_of_finite k

local notation "π₁" => arithmeticFirstProjection πtC
local notation "πE" => tameArithmeticProjection E κ cE jE xE
local notation "qE" => arithmeticFirstProjection πE
local notation "IE" => constantCoverTameFirstQuotientEquiv k κ E c j Ω
local notation "eE" => KummerTheory.fixingSubgroupContinuousEquiv E
local notation "hE" => constantCoverTameFirstQuotientEquiv_arithmetic k κ E c j Ω
local notation "PointsE" => (Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c))
local notation "nativeE" => constantCoverRationalPointOfOriginal c j
local notation "TopE" => (⊤ : OpenSubgroup Gal(κ/E))

/-- A section of the native constant cover in the original arithmetic quotient. -/
def originalConstantCoverSection (s : ArithmeticSection qE TopE) : ArithmeticSection π₁ GC :=
  sectionOfReparametrized π₁ GC eE (s.transport IE hE)

/-- On the original group, its values come from literal inclusion after
restricting arithmetic labels along the extension of constants. -/
theorem originalConstantCoverSection_apply (s : ArithmeticSection qE TopE) (σ : GC) :
    (originalConstantCoverSection k κ E c j Ω s).hom σ =
      (IE (s.hom ⟨eE σ, by trivial⟩)).val := rfl

/-- The point class over E, expressed over the corresponding open subgroup
of the original arithmetic marking. -/
def originalConstantCoverPointSectionClass (P : PointsE) :
    Quotient (geometricConjugacySetoid π₁ GC) :=
  (geometricSectionClassesReparametrizationEquiv π₁ GC eE).symm <|
    geometricSectionClassesTransportEquiv IE hE TopE
      (rationalPointSectionClass E κ cE jE xE (nativeE P))

/-- The comparisons of labels and first quotients identify any native point
representative with the corresponding section in the original group. -/
theorem originalConstantCoverPointSectionClass_eq (P : PointsE)
    (t : fiber (ξ E κ ≫ (nativeE P).val) ≅ fiber xE) :
    originalConstantCoverPointSectionClass k κ E c j Ω P = Quotient.mk _
      (originalConstantCoverSection k κ E c j Ω
        (rationalPointFirstSection E κ cE jE xE (nativeE P).val (nativeE P).property t)) := by
  unfold originalConstantCoverPointSectionClass
  rw [rationalPointSectionClass_eq E κ cE jE xE _ t,
    geometricSectionClassesTransportEquiv_apply]
  exact geometricSectionClassesReparametrizationEquiv_symm_apply π₁ GC eE _

/-- The original rational-point representative can be evaluated directly
from its pointed étale Galois map and the two quotient maps. -/
theorem originalConstantCoverPointSection_apply (P : PointsE)
    (t : fiber (ξ E κ ≫ (nativeE P).val) ≅ fiber xE) (σ : GC) :
    (originalConstantCoverSection k κ E c j Ω
      (rationalPointFirstSection E κ cE jE xE (nativeE P).val (nativeE P).property t)).hom σ =
      arithmeticFirstMk (πtC).toMonoidHom.ker (tameProjection c j xC
        (iE (repointedFieldPointGaloisHom E κ (nativeE P).val xE t (eE σ)))) := by
  let a := repointedFieldPointGaloisHom E κ (nativeE P).val xE t (eE σ)
  let d := tameProjection cE jE xE a
  let I := constantCoverTameEquivArithmeticPreimage k κ E c j Ω
  let mk := arithmeticFirstMk (πtC).toMonoidHom.ker
  let s := rationalPointFirstSection E κ cE jE xE (nativeE P).val (nativeE P).property t
  calc
    _ = (IE (s.hom ⟨eE σ, trivial⟩)).val :=
      originalConstantCoverSection_apply k κ E c j Ω s σ
    _ = (IE (arithmeticFirstMk (πE).toMonoidHom.ker d)).val :=
      congrArg (fun q => (IE q).val)
        (rationalPointFirstSection_apply E κ cE jE xE (nativeE P).val (nativeE P).property t
          ⟨eE σ, trivial⟩)
    _ = mk (I d).val := congrArg Subtype.val
      (constantCoverTameFirstQuotientEquiv_apply_mk k κ E c j Ω d)
    _ = _ := congrArg mk (constantCoverTameEquivArithmeticPreimage_coe k κ E c j Ω a)

end NativeTameConstantCover

end EtaleFundamentalGroups.Tame
