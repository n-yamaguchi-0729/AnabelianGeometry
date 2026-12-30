/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverArithmeticLifts
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-!
# Rational places in the original arithmetic first quotient

The rational residue map is constructed from the place itself. Equal original
decomposition images then give equal full inertia images and matching lifts of
every constant automorphism. In particular, neither an inertia comparison nor
a choice of matching Frobenius lifts is an input to Kummer point separation.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale SchemeTheory
open AlgebraicCurve ProCGroups.Abelian EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.FiniteField

universe u

section Residue

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- Evaluation on the valuation ring at a rational place is its rational
residue homomorphism, with the original coefficient embedding. -/
def rationalPlaceResidueMap (p : Place k F) (hp : p.IsRational) :
    p.toValuationSubring →ₐ[k] k where
  toFun a := p.evalAt (a : F)
  map_one' := p.evalAt_one
  map_mul' a b := p.evalAt_mul hp a.property b.property
  map_zero' := by
    have h := p.evalAt_algebraMap (0 : k)
    rw [map_zero] at h
    exact h
  map_add' a b := p.evalAt_add_of_mem hp a.property b.property
  commutes' a := by
    change p.evalAt ((algebraMap k p.toValuationSubring a : p.toValuationSubring) : F) = a
    rw [p.coe_algebraMap]
    exact p.evalAt_algebraMap a

/-- The constructed residue map has the actual valuation-ring maximal ideal. -/
theorem rationalPlaceResidueMap_ker (p : Place k F) (hp : p.IsRational) :
    RingHom.ker (rationalPlaceResidueMap p hp).toRingHom =
      IsLocalRing.maximalIdeal p.toValuationSubring := by
  ext a
  change p.evalAt (a : F) = 0 ↔ a ∈ IsLocalRing.maximalIdeal p.toValuationSubring
  rw [← IsLocalRing.residue_eq_zero_iff]
  have ha := p.algebraMap_evalAt hp a.property
  constructor
  · intro h
    rw [h, map_zero] at ha
    exact ha.symm
  · intro h
    apply p.algebraMap_residueField_injective
    rw [map_zero, ha]
    exact h

end Residue

section FirstQuotient

attribute [local instance] normalizationCommAlgGaloisAction

variable (k F κ Ω : Type u)
  [Field k] [Finite k] [Field F] [Field κ] [Field Ω]
  [Algebra k F] [Algebra k κ] [Algebra k Ω]
  [Algebra F Ω] [Algebra κ Ω]
  [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsGalois F Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsSepClosure F Ω] [IsSepClosed Ω]
  {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
  (hbase : (ξ F Ω ≫ j) ≫ c = ξ k Ω)
  (p p' : Place k F) (hp : p.IsRational) (hp' : p'.IsRational)
  [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
  [IsScalarTower k p.toValuationSubring Ω]
  [Algebra p'.toValuationSubring Ω] [IsScalarTower p'.toValuationSubring F Ω]
  [IsScalarTower k p'.toValuationSubring Ω]
  (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
  (Q' : Ideal (normalizationCommAlgCat p'.toValuationSubring Ω)) [Q'.IsMaximal]

local notation "π" => arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)
local notation "qFirst" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom
    (arithmeticFirstMk (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))))
  (ContinuousMonoidHom.toMonoidHom (fieldSourceAbsoluteGaloisHom F Ω j))

omit [Finite k] in
include hbase hp hp' in
/-- Equal native decomposition images force equality of the entire inertia
images, including the wild part, in the same arithmetic first quotient. -/
theorem rationalPlace_firstInertiaImage_eq_of_firstDecompositionImage_eq
    (hD : ((qFirst).comp
        (normalizationDecompositionInclusion p.toValuationSubring F Ω Q)).range =
      ((qFirst).comp
        (normalizationDecompositionInclusion p'.toValuationSubring F Ω Q')).range) :
    (Q.inertia Gal(Ω/F)).map qFirst = (Q'.inertia Gal(Ω/F)).map qFirst := by
  have hI := normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
    k p.toValuationSubring F κ Ω Q (rationalPlaceResidueMap p hp)
    (rationalPlaceResidueMap_ker p hp) c j hbase
    (arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom
    (arithmeticFirstProjection π).toMonoidHom rfl
  have hI' := normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
    k p'.toValuationSubring F κ Ω Q' (rationalPlaceResidueMap p' hp')
    (rationalPlaceResidueMap_ker p' hp') c j hbase
    (arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom
    (arithmeticFirstProjection π).toMonoidHom rfl
  exact hI.symm.trans ((congrArg
    (fun D => D ⊓ (arithmeticFirstProjection π).toMonoidHom.ker) hD).trans hI')

omit [IsScalarTower k p'.toValuationSubring Ω] [Q'.IsMaximal] in
include hbase hp in
/-- Every marked constant automorphism has matching lifts in two original
decomposition groups with equal first-quotient images. -/
theorem rationalPlace_exists_matching_firstDecomposition_lifts
    (hD : ((qFirst).comp
        (normalizationDecompositionInclusion p.toValuationSubring F Ω Q)).range =
      ((qFirst).comp
        (normalizationDecompositionInclusion p'.toValuationSubring F Ω Q')).range)
    (σ : Gal(κ/k)) :
    ∃ d : normalizationDecompositionGroup p.toValuationSubring F Ω Q,
    ∃ e : normalizationDecompositionGroup p'.toValuationSubring F Ω Q',
      (d.val.restrictScalars k).restrictNormal κ = σ ∧
      (e.val.restrictScalars k).restrictNormal κ = σ ∧
      qFirst d.val = qFirst e.val := by
  obtain ⟨d, hd⟩ := exists_normalLocalDecomposition_lift_constants
    k p.toValuationSubring F κ Ω Q (rationalPlaceResidueMap p hp)
    (rationalPlaceResidueMap_ker p hp) σ
  have hm : qFirst d.val ∈ ((qFirst).comp
      (normalizationDecompositionInclusion p'.toValuationSubring F Ω Q')).range :=
    hD ▸ (show qFirst d.val ∈ ((qFirst).comp
      (normalizationDecompositionInclusion p.toValuationSubring F Ω Q)).range
      from ⟨d, rfl⟩)
  obtain ⟨e, he⟩ := hm
  have hlabel (γ : Gal(Ω/F)) :
      arithmeticFirstProjection π (qFirst γ) =
        (γ.restrictScalars k).restrictNormal κ :=
    fieldSource_arithmetic_restriction_of_finite_base k F κ Ω c j hbase γ
  refine ⟨d, e, hd, ?_, he.symm⟩
  exact (hlabel e.val).symm.trans
    ((congrArg (arithmeticFirstProjection π) he).trans ((hlabel d.val).trans hd))

end FirstQuotient

end AnabelianGeometry.FiniteField
