/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverQuotients
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverGeometricity
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints

/-!
# The constant cover's first quotient at its original generic point

The actual generic field embedding reconstructs the selected geometric
point of the finite constant cover. Transporting the original first quotient
equivalence along this literal equality gives one common comparison for
sections, decomposition groups, and finite-cover evaluations. Its generic
Galois formula retains the same ambient field automorphism.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyConnected f]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ f (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback f) (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (Spec.map (CommRingCat.ofHom (algebraMap k E))) f

private local instance constantCoverIntegral : IsIntegral (W).left := by
  have : ConnectedSpace (W).left :=
    GeometricallyConnected.geometrically_connectedSpace
      (Spec.map (CommRingCat.ofHom (algebraMap k E)))
      (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k E))) f)
      (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f)
      (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f).flip
  have : CategoryTheory.PreGaloisCategory.IsConnected W :=
    isConnected_of_connectedSpace_left W
  exact isIntegral_left_of_isConnected_finiteEtale W

private local instance constantPullbackIntegral :
    IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) := by
  exact (show IsIntegral (W).left from inferInstance)

/-- The original first quotient comparison based at the constant cover's
own generic point under its actual selected function-field embedding. -/
def constantCoverGenericFirstQuotientEquiv :
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    ArithmeticFirstQuotient (arithmeticFundamentalGroupHom E κ fE
      ((W).left.genericExtensionMorphism Ω)).toMonoidHom.ker ≃ₜ*
        arithmeticPreimage (arithmeticFirstProjection π) G := by
  intro instLΩ
  let FirstEquiv (p : Spec (.of Ω) ⟶ (W).left) :=
    ArithmeticFirstQuotient (arithmeticFundamentalGroupHom E κ fE p).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticFirstProjection π) G
  exact Eq.ndrec (motive := FirstEquiv)
    (constantCoverFirstQuotientEquiv k κ E f (U.genericExtensionMorphism Ω) G hfix a ha)
    (constantCover_genericPoint k κ Ω f E).symm

omit [IsSepClosure U.functionField Ω] in
/-- The generic-point comparison still evaluates to the original pointed
inclusion of the actual finite constant cover. -/
theorem constantCoverGenericFirstQuotientEquiv_apply_mk :
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    ∀ γ : π₁ᵉᵗ((W).left.genericExtensionMorphism Ω),
      (constantCoverGenericFirstQuotientEquiv k κ Ω f E G hfix a ha
          (arithmeticFirstMk (arithmeticFundamentalGroupHom E κ fE
            ((W).left.genericExtensionMorphism Ω)).toMonoidHom.ker γ) :
        ArithmeticFirstQuotient (π).toMonoidHom.ker) =
      arithmeticFirstMk (π).toMonoidHom.ker
        (pointedFundamentalGroupHom (W).hom ((W).left.genericExtensionMorphism Ω)
          (U.genericExtensionMorphism Ω) (constantCover_genericPoint_comp k κ Ω f E) γ) := by
  intro instLΩ γ
  let FirstEquiv (p : Spec (.of Ω) ⟶ (W).left) :=
    ArithmeticFirstQuotient (arithmeticFundamentalGroupHom E κ fE p).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticFirstProjection π) G
  have ht := geometricPoint_transport_property
    (B := FirstEquiv)
    (R := fun p e => ∀ hc : p ≫ (W).hom = U.genericExtensionMorphism Ω,
      ∀ δ : π₁ᵉᵗ(p),
        (e (arithmeticFirstMk (arithmeticFundamentalGroupHom E κ fE p).toMonoidHom.ker δ) :
            ArithmeticFirstQuotient (π).toMonoidHom.ker) =
          arithmeticFirstMk (π).toMonoidHom.ker
            (pointedFundamentalGroupHom (W).hom p (U.genericExtensionMorphism Ω) hc δ))
    (constantCover_genericPoint k κ Ω f E).symm
    (constantCoverFirstQuotientEquiv k κ E f (U.genericExtensionMorphism Ω) G hfix a ha)
    (fun _ => constantCoverFirstQuotientEquiv_apply_mk
      k κ E f (U.genericExtensionMorphism Ω) G hfix a ha)
  exact ht (constantCover_genericPoint_comp k κ Ω f E) γ

omit [IsSepClosure U.functionField Ω] in
/-- The same generic-point comparison preserves the literal arithmetic
marking over the finite constant field. -/
theorem constantCoverGenericFirstQuotientEquiv_arithmetic :
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    ∀ x : ArithmeticFirstQuotient (arithmeticFundamentalGroupHom E κ fE
      ((W).left.genericExtensionMorphism Ω)).toMonoidHom.ker,
      reparametrizedArithmetic (arithmeticFirstProjection π) G a
          (constantCoverGenericFirstQuotientEquiv k κ Ω f E G hfix a ha x) =
        arithmeticFirstProjection (arithmeticFundamentalGroupHom E κ fE
          ((W).left.genericExtensionMorphism Ω)) x := by
  intro instLΩ x
  let FirstEquiv (p : Spec (.of Ω) ⟶ (W).left) :=
    ArithmeticFirstQuotient (arithmeticFundamentalGroupHom E κ fE p).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticFirstProjection π) G
  have ht := geometricPoint_transport_property
    (B := FirstEquiv)
    (R := fun p e => ∀ y,
      reparametrizedArithmetic (arithmeticFirstProjection π) G a (e y) =
        arithmeticFirstProjection (arithmeticFundamentalGroupHom E κ fE p) y)
    (constantCover_genericPoint k κ Ω f E).symm
    (constantCoverFirstQuotientEquiv k κ E f (U.genericExtensionMorphism Ω) G hfix a ha)
    (constantCoverFirstQuotientEquiv_arithmetic
      k κ E f (U.genericExtensionMorphism Ω) G hfix a ha)
  exact ht x

/-- On every actual generic field automorphism, the first quotient comparison
is the original scalar restriction of that very same automorphism. -/
theorem constantCoverGenericFirstQuotientEquiv_genericGalois :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    let := constantCover_genericField_isScalarTower k κ Ω f E
    let := constantCover_isSepClosure k κ Ω f E
    ∀ τ : Gal(Ω/(W).left.functionField),
      (constantCoverGenericFirstQuotientEquiv k κ Ω f E G hfix a ha
          (firstNormalizationGaloisMap (U := (W).left) Ω (arithmeticFundamentalGroupHom E κ fE
            ((W).left.genericExtensionMorphism Ω)) τ) :
        ArithmeticFirstQuotient (π).toMonoidHom.ker) =
      firstNormalizationGaloisMap Ω π (τ.restrictScalars U.functionField) := by
  intro instFL instLΩ towerFLΩ instSep τ
  have hm := constantCoverGenericFirstQuotientEquiv_apply_mk k κ Ω f E G hfix a ha
    (absoluteGenericGaloisToFundamentalGroup (W).left Ω τ)
  have hs := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom (W).left Ω) τ
  have hn := pointedFundamentalGroupHom_fieldSource_eq_absoluteGenericGalois
    (U := U) (V := (W).left) (W).left.functionField Ω
    (W).hom ((W).left.fromSpecStalk (genericPoint (W).left))
    (constantCover_genericPoint_comp k κ Ω f E) τ
  exact hm.trans (congrArg (arithmeticFirstMk (π).toMonoidHom.ker)
    ((congrArg (pointedFundamentalGroupHom (W).hom ((W).left.genericExtensionMorphism Ω)
      (U.genericExtensionMorphism Ω) (constantCover_genericPoint_comp k κ Ω f E)) hs).trans hn))

end AnabelianGeometry.FiniteField.ArithmeticSection
