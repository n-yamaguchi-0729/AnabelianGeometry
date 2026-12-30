/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantIntermediateInclusion
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedDeckConjugation
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FieldCoverQuotient

/-! # Deck transformations of constant field covers -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

universe uConstantDeck

section ConstantDeck

variable (k E κ : Type uConstantDeck) [Field k] [Field E] [Field κ]
  [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
  [FiniteDimensional k E] [_root_.IsGalois k E] [IsSepClosed κ]

/-- The specified finite-field deck automorphism acts on the literal
inclusion point by the specified ambient automorphism extending it. -/
theorem originalInclusionConstantFiberPoint_deck
    (σ : Gal(E/k)) (γ : Gal(κ/k))
    (hγ : ∀ a : E, γ (algebraMap E κ a) = algebraMap E κ (σ a)) :
    (fib k κ).map (EtaleFundamentalGroups.fieldAlgEquivToFiniteEtaleAut k E σ).asIso.hom
        (originalInclusionConstantFiberPoint k E κ) =
      γ • originalInclusionConstantFiberPoint k E κ := by
  let d : originalConstantFieldCover k E ⟶ originalConstantFieldCover k E :=
    (EtaleFundamentalGroups.fieldAlgEquivToFiniteEtaleAut k E σ).asIso.hom
  change (fib k κ).map d (originalInclusionConstantFiberPoint k E κ) =
    γ • originalInclusionConstantFiberPoint k E κ
  apply (fiberObjEquivHom (ξ k κ) (originalConstantFieldCover k E)).injective
  rw [← fiberObjEquivHom_naturality (ξ k κ) d (originalInclusionConstantFiberPoint k E κ),
    originalInclusionConstantFiberPoint_hom,
    algEquiv_smul_fiber_def, Equiv.apply_symm_apply,
    originalInclusionConstantFiberPoint_hom]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap E κ)) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom) =
    Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap E κ))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun r : E →+* κ => Spec.map (CommRingCat.ofHom r))
    (RingHom.ext fun a => (hγ a).symm)

variable [IsSepClosure k κ]

/-- The actual constant deck map and an original arithmetic element with
that coefficient action move the selected cover point in exactly the same way. -/
theorem arithmeticConstantFieldFiberPoint_deck
    {X : Scheme.{uConstantDeck}} (f : X ⟶ Spec (.of k))
    {Ω : Type uConstantDeck} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (σ : Gal(E/k)) (g : π₁ᵉᵗ(xi))
    (hg : ∀ a : E, arithmeticFundamentalGroupHom k κ f xi g
      (algebraMap E κ a) = algebraMap E κ (σ a)) :
    (fiber xi).map ((pullback f).map
        (EtaleFundamentalGroups.fieldAlgEquivToFiniteEtaleAut k E σ).asIso.hom)
        (arithmeticConstantFieldFiberPoint k E κ f xi) =
      g • arithmeticConstantFieldFiberPoint k E κ f xi := by
  let d : originalConstantFieldCover k E ⟶ originalConstantFieldCover k E :=
    (EtaleFundamentalGroups.fieldAlgEquivToFiniteEtaleAut k E σ).asIso.hom
  change (fiber xi).map ((pullback f).map d)
      (arithmeticConstantFieldFiberPoint k E κ f xi) =
    g • arithmeticConstantFieldFiberPoint k E κ f xi
  apply (arithmeticConstantFiberEquiv k κ f xi (originalConstantFieldCover k E)).injective
  rw [arithmeticConstantFiberEquiv_naturality k κ f xi d
    (arithmeticConstantFieldFiberPoint k E κ f xi), arithmeticConstantFiberEquiv_smul]
  change (fib k κ).map d
        ((arithmeticConstantFiberEquiv k κ f xi (originalConstantFieldCover k E))
          ((arithmeticConstantFiberEquiv k κ f xi (originalConstantFieldCover k E)).symm
            (originalInclusionConstantFiberPoint k E κ))) =
    arithmeticFundamentalGroupHom k κ f xi g •
      ((arithmeticConstantFiberEquiv k κ f xi (originalConstantFieldCover k E))
        ((arithmeticConstantFiberEquiv k κ f xi (originalConstantFieldCover k E)).symm
          (originalInclusionConstantFiberPoint k E κ)))
  rw [Equiv.apply_symm_apply]
  exact originalInclusionConstantFiberPoint_deck k E κ σ
    (arithmeticFundamentalGroupHom k κ f xi g) hg

/-- Restricting the original arithmetic label supplies the actual finite
deck action; no additional deck-label compatibility is assumed. -/
theorem arithmeticConstantFieldFiberPoint_restrictNormal
    {X : Scheme.{uConstantDeck}} (f : X ⟶ Spec (.of k))
    {Ω : Type uConstantDeck} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (g : π₁ᵉᵗ(xi)) :
    let σ := (arithmeticFundamentalGroupHom k κ f xi g).restrictNormal E
    (fiber xi).map ((pullback f).map
        (EtaleFundamentalGroups.fieldAlgEquivToFiniteEtaleAut k E σ).asIso.hom)
        (arithmeticConstantFieldFiberPoint k E κ f xi) =
      g • arithmeticConstantFieldFiberPoint k E κ f xi := by
  intro σ
  exact arithmeticConstantFieldFiberPoint_deck k E κ f xi σ g
    (fun a => (AlgEquiv.restrictNormal_commutes
      (arithmeticFundamentalGroupHom k κ f xi g) E a).symm)

/-- The original arithmetic element gives a comparison for its actual
constant deck pullback. The induced map on the same native covering group
is conjugation under the original pointed inclusion. -/
theorem exists_arithmeticConstantFieldDeckFiberIso
    {X : Scheme.{uConstantDeck}} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
    {Ω : Type uConstantDeck} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (g : π₁ᵉᵗ(xi)) :
    let A := (pullback f).obj (originalConstantFieldCover k E)
    let z := arithmeticConstantFieldLift k E κ f xi
    let hz := arithmeticConstantFieldLift_comp k E κ f xi
    let σ := (arithmeticFundamentalGroupHom k κ f xi g).restrictNormal E
    let d := Aut.of ((pullback f).mapIso
      (EtaleFundamentalGroups.fieldAlgEquivToFiniteEtaleAut k E σ).asIso)
    ∃ t : pullback d.asIso.hom.left ⋙ fiber z ≅ fiber z,
      ∀ a : π₁ᵉᵗ(z),
        pointedFundamentalGroupHom A.hom z xi hz
            (autHomOfCompIso (pullback d.asIso.hom.left) t a) =
          g⁻¹ * pointedFundamentalGroupHom A.hom z xi hz a * g := by
  intro A z hz σ d
  have hw : (fiberObjEquivHom xi A).symm (Over.homMk z hz) =
      arithmeticConstantFieldFiberPoint k E κ f xi :=
    actualFiberPointLift_fiberPoint xi A (arithmeticConstantFieldFiberPoint k E κ f xi)
  apply exists_pointedDeckGeometricFiberIso_conjugation A z xi hz d g
  rw [hw]
  exact arithmeticConstantFieldFiberPoint_restrictNormal k E κ f xi g

end ConstantDeck

universe uDeckScheme

/-- The finite constant-cover deck is the existing literal coefficient
isomorphism, as equality of actual scheme maps with both projections fixed. -/
theorem constantFieldDeck_hom_eq_coefficientBaseChangeIso
    (k E : Type uDeckScheme) [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [_root_.IsGalois k E]
    {X : Scheme.{uDeckScheme}} (f : X ⟶ Spec (.of k)) (σ : Gal(E/k)) :
    (((pullback f).mapIso
        (EtaleFundamentalGroups.fieldAlgEquivToFiniteEtaleAut k E σ).asIso).hom).left =
      (coefficientBaseChangeIso k E f σ).hom := by
  apply Limits.pullback.hom_ext
  · exact (Limits.pullback.lift_fst _ _ _).trans
      (coefficientBaseChangeIso_hom_fst k E f σ).symm
  · exact (Limits.pullback.lift_snd _ _ _).trans
      (coefficientBaseChangeIso_hom_snd k E f σ).symm

end AlgebraicGeometry.FiniteEtale
