/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Kummer.NativeKummerFieldSource
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSourceArithmetic
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationResidueEvaluation
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationResidueConstantDecomposition
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers

/-!
# Native Kummer evaluation at original normalization primes

An actual root is integral over the original affine ring. Its reduction at
the original normalization prime is transported through the proved constant
residue isomorphism, retaining the fixed embedding into the constant closure.
The actual decomposition action is equivariant for this map. At the finite
field detection level, its Frobenius scalar is the original residue value of
the unit. Matching first-quotient elements therefore gives equal values in
the same constant closure, rather than only an equality of closed points.

The Frobenius-label hypotheses specify the decomposition elements being
compared. Producing those elements after the necessary finite restriction of
constants is a separate step; this file does not assume rationality of every
closed point over the original field.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry SchemeTheory ProCGroups.Abelian
open AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia
open scoped Pointwise

namespace AnabelianGeometry.FiniteField.NativeKummer

attribute [local instance] Ideal.Quotient.field normalizationCommAlgGaloisAction

variable (k A κ Ω : Type)
  [Field k] [CommRing A] [Field κ] [Field Ω]
  [Algebra k A] [Algebra k κ] [Algebra k Ω]
  [Algebra A Ω] [Algebra κ Ω]
  [IsScalarTower k A Ω] [IsScalarTower k κ Ω]
  [Algebra.IsAlgebraic k κ] [Algebra.FiniteType k A] [IsAlgClosed κ]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]

variable (F : Type) [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]
  [Algebra F Ω] [IsScalarTower A F Ω] [IsScalarTower k F Ω]
  [IsGalois F Ω] [IsAlgClosure k κ]

variable [Fintype k]

omit [Algebra k A] [Algebra k Ω] [IsScalarTower k A Ω] [Algebra.FiniteType k A] in
/-- An actual root of the original unit is an element of the original
normalization, by its original monic equation. -/
def rootInNormalization (a : Aˣ) (r : Ω)
    (hr : r ^ Nat.card kˣ = algebraMap A Ω (a : A)) : normalizationCommAlgCat A Ω :=
  ⟨r, ⟨Polynomial.X ^ Nat.card kˣ - Polynomial.C (a : A),
    Polynomial.monic_X_pow_sub_C _ (Nat.card_pos (α := kˣ)).ne', by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      exact sub_eq_zero.mpr hr⟩⟩

omit [Algebra k A] [Algebra k Ω] [IsScalarTower k A Ω] [Algebra.FiniteType k A] in
/-- The integral root retains its original equation. -/
theorem rootInNormalization_pow (a : Aˣ) (r : Ω)
    (hr : r ^ Nat.card kˣ = algebraMap A Ω (a : A)) :
    rootInNormalization k A Ω a r hr ^ Nat.card kˣ =
      algebraMap A (normalizationCommAlgCat A Ω) (a : A) :=
  Subtype.ext hr

/-- The actual Frobenius displacement scalar of an original Kummer root is
the original unit's residue in the fixed constant closure. -/
theorem normalizationValue_eq_of_frobenius_rootScale
    (a : Aˣ) (r : Ω) (hr : r ^ Nat.card kˣ = algebraMap A Ω (a : A))
    (d : normalizationDecompositionGroup A F Ω Q)
    (hd : (d.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (u : kˣ) (hu : d.val r = algebraMap k Ω (u : k) * r) :
    normalizationResidueConstantMap k A κ Ω Q (a : A) = algebraMap k κ (u : k) := by
  classical
  let b := rootInNormalization k A Ω a r hr
  let x := normalizationResidueValue k A κ Ω Q b
  have hpow : x ^ Nat.card kˣ = normalizationResidueConstantMap k A κ Ω Q (a : A) :=
    (map_pow (normalizationResidueValue k A κ Ω Q) b _).symm.trans
      ((congrArg (normalizationResidueValue k A κ Ω Q)
        (rootInNormalization_pow k A Ω a r hr)).trans
          (normalizationResidueValue_coefficient k A κ Ω Q (a : A)))
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow (Nat.card_pos (α := kˣ)).ne'] at hpow
    exact (a.isUnit.map (normalizationResidueConstantMap k A κ Ω Q).toRingHom).ne_zero
      hpow.symm
  have hscale : d.val • b =
      arithmeticConstantNormalizationMap k A κ Ω (algebraMap k κ (u : k)) * b := by
    apply Subtype.ext
    have haction := congrArg (fun t : normalizationCommAlgCat A Ω →+* Ω => t b)
      (normalizationCommAlg_action_comp_inclusion A F Ω d.val)
    change d.val r = (show integralClosure A Ω from d.val • b).val at haction
    change (show integralClosure A Ω from d.val • b).val =
      algebraMap κ Ω (algebraMap k κ (u : k)) * r
    exact haction.symm.trans
      (hu.trans (congrArg (· * r) (IsScalarTower.algebraMap_apply k κ Ω (u : k))))
  let v := normalizationResidueValue k A κ Ω Q
  let c := arithmeticConstantNormalizationMap k A κ Ω
  have hvalue : FiniteField.frobeniusAlgEquivOfAlgebraic k κ x =
      algebraMap k κ (u : k) * x := by
    calc
      _ = ((d.val.restrictScalars k).restrictNormal κ) x :=
        (congrArg (fun σ : κ ≃ₐ[k] κ => σ x) hd).symm
      _ = v (d.val • b) :=
        (normalizationResidueValue_equivariant k A κ Ω Q F d b).symm
      _ = v (c (algebraMap k κ (u : k)) * b) := congrArg v hscale
      _ = v (c (algebraMap k κ (u : k))) * v b := map_mul v _ b
      _ = algebraMap k κ (u : k) * x :=
        congrArg (· * x) (normalizationResidueValue_constant k A κ Ω Q _)
  have hfrob : x ^ Nat.card k = algebraMap k κ (u : k) * x := by
    rw [Nat.card_eq_fintype_card]
    exact (congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic k κ) x).symm.trans hvalue
  have hcard : Nat.card kˣ + 1 = Nat.card k := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
  apply mul_right_cancel₀ hx
  calc
    _ = x ^ Nat.card kˣ * x := congrArg (· * x) hpow.symm
    _ = x ^ (Nat.card kˣ + 1) := (pow_succ x _).symm
    _ = x ^ Nat.card k := congrArg (fun n => x ^ n) hcard
    _ = algebraMap k κ (u : k) * x := hfrob

variable [IsSepClosure F Ω] [IsSepClosed Ω]

/-- Equality of the original first-quotient decomposition elements gives
equality of actual unit evaluations at the two original normalization primes.
Both evaluations use the same prescribed constant embedding. -/
theorem normalizationValues_eq_of_firstMk_eq
    (Q' : Ideal (normalizationCommAlgCat A Ω)) [Q'.IsMaximal]
    (a : Aˣ) {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (π : π₁ᵉᵗ(Spec.algebraMap A Ω) →ₜ* Γ)
    (d : normalizationDecompositionGroup A F Ω Q)
    (e : normalizationDecompositionGroup A F Ω Q')
    (hd : (d.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (he : (e.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (heq : arithmeticFirstMk π.toMonoidHom.ker (affineFieldSourceHom A F Ω d.val) =
      arithmeticFirstMk π.toMonoidHom.ker (affineFieldSourceHom A F Ω e.val)) :
    normalizationResidueConstantMap k A κ Ω Q (a : A) =
      normalizationResidueConstantMap k A κ Ω Q' (a : A) := by
  classical
  have : NeZero (Nat.card kˣ : Ω) := ⟨(by
    have hn : IsUnit (Nat.card kˣ : Ω) := finiteDegree_isUnit k Ω
    exact hn.ne_zero)⟩
  obtain ⟨r, hr⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap A Ω (a : A)) (Nat.card kˣ)
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.card_pos (α := kˣ)).ne'] at hr
    exact (a.isUnit.map (algebraMap A Ω)).ne_zero hr.symm
  have hdpow : r ^ Nat.card kˣ = (d.val r) ^ Nat.card kˣ := by
    rw [← map_pow, hr]
    exact ((d.val.restrictScalars A).commutes (a : A)).symm
  obtain ⟨u, hu, _⟩ := finiteField_rootScale k (algebraMap k Ω) r (d.val r) hr0 hdpow
  have hroot := root_eq_of_affineFieldSource_firstMk_eq A F Ω a k π d.val e.val heq r hr
  exact (normalizationValue_eq_of_frobenius_rootScale k A κ Ω Q F a r hr d hd u hu.symm).trans
    (normalizationValue_eq_of_frobenius_rootScale k A κ Ω Q' F a r hr e he u
      (hroot.symm.trans hu.symm)).symm

omit [IsSepClosure F Ω] [IsSepClosed Ω] in
/-- Any image map with the original constant restriction matches actual
normalization lifts, independently of the group receiving their images. -/
private theorem exists_matching_normalizationDecomposition_lifts
    [IsIntegrallyClosed A]
    (Q' : Ideal (normalizationCommAlgCat A Ω))
    {P : Type*} [Group P] [TopologicalSpace P]
    (q : Gal(Ω/F) →ₜ* P) (r : P →ₜ* Gal(κ/k))
    (hr : ∀ γ : Gal(Ω/F), r (q γ) = (γ.restrictScalars k).restrictNormal κ)
    (hFrob : FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∈
      (normalizationResidueConstantField k A κ Ω Q).fixingSubgroup)
    (hD :
      (q.toMonoidHom.comp (normalizationDecompositionInclusion A F Ω Q)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion A F Ω Q')).range) :
    ∃ (d : normalizationDecompositionGroup A F Ω Q)
      (e : normalizationDecompositionGroup A F Ω Q'),
      (d.val.restrictScalars k).restrictNormal κ =
        FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∧
      (e.val.restrictScalars k).restrictNormal κ =
        FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∧
      q d.val = q e.val := by
  have hinclusion (I : Ideal (normalizationCommAlgCat A Ω))
      (z : normalizationDecompositionGroup A F Ω I) :
      normalizationDecompositionInclusion A F Ω I z = z.val := rfl
  have hcomp (I : Ideal (normalizationCommAlgCat A Ω))
      (z : normalizationDecompositionGroup A F Ω I) :
      (q.toMonoidHom.comp (normalizationDecompositionInclusion A F Ω I)) z = q z.val :=
    (MonoidHom.comp_apply q.toMonoidHom
      (normalizationDecompositionInclusion A F Ω I) z).trans
        (congrArg q (hinclusion I z))
  obtain ⟨d, hd⟩ := exists_normalizationDecomposition_lift_selected_constants
    k A F κ Ω Q (FiniteField.frobeniusAlgEquivOfAlgebraic k κ) hFrob
  have hmemQ : q d.val ∈
      (q.toMonoidHom.comp (normalizationDecompositionInclusion A F Ω Q)).range :=
    ⟨d, hcomp Q d⟩
  have hmem : q d.val ∈
      (q.toMonoidHom.comp (normalizationDecompositionInclusion A F Ω Q')).range :=
    hD ▸ hmemQ
  obtain ⟨e, heq⟩ := hmem
  have heqQ : q e.val = q d.val := (hcomp Q' e).symm.trans heq
  have hlabel : r (q e.val) = r (q d.val) := congrArg r heqQ
  have he : (e.val.restrictScalars k).restrictNormal κ =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ :=
    (hr e.val).symm.trans (hlabel.trans ((hr d.val).trans hd))
  exact ⟨d, e, hd, he, heqQ.symm⟩

/-- Equal actual decomposition images force equal values of every original
unit as soon as the chosen finite-field Frobenius fixes the constants selected
by the first prime. The lifting and the second Frobenius label are proved
from the native decomposition and arithmetic maps. -/
theorem normalizationValues_eq_of_decompositionImage_eq
    [IsDomain A] [IsIntegrallyClosed A] [IsSepClosure k κ]
    (Q' : Ideal (normalizationCommAlgCat A Ω)) [Q'.IsMaximal]
    (hFrob : FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∈
      (normalizationResidueConstantField k A κ Ω Q).fixingSubgroup)
    (hD :
      let π := FiniteEtale.arithmeticFundamentalGroupHom k κ
        (Spec.algebraMap k A) (Spec.algebraMap A Ω)
      let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (affineFieldSourceHom A F Ω)
      (q.toMonoidHom.comp (normalizationDecompositionInclusion A F Ω Q)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion A F Ω Q')).range)
    (a : Aˣ) :
    normalizationResidueConstantMap k A κ Ω Q (a : A) =
      normalizationResidueConstantMap k A κ Ω Q' (a : A) := by
  let π : π₁ᵉᵗ(Spec.algebraMap A Ω) →ₜ* Gal(κ/k) :=
    FiniteEtale.arithmeticFundamentalGroupHom k κ
      (Spec.algebraMap k A) (Spec.algebraMap A Ω)
  let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (affineFieldSourceHom A F Ω)
  let r := arithmeticFirstProjection π
  have hq (γ : Gal(Ω/F)) : q γ =
      arithmeticFirstMk π.toMonoidHom.ker (affineFieldSourceHom A F Ω γ) :=
    congrFun (ContinuousMonoidHom.coe_comp
      (arithmeticFirstMk π.toMonoidHom.ker) (affineFieldSourceHom A F Ω)) γ
  have hr (γ : Gal(Ω/F)) : r (q γ) = (γ.restrictScalars k).restrictNormal κ :=
    (congrArg r (hq γ)).trans
      ((arithmeticFirstProjection_apply_mk π (affineFieldSourceHom A F Ω γ)).trans
        (affineFieldSource_arithmetic_restriction k F κ Ω A γ))
  obtain ⟨d, e, hd, he, heq⟩ := exists_matching_normalizationDecomposition_lifts
    k A κ Ω Q F Q' q r hr hFrob hD
  have heq' : arithmeticFirstMk π.toMonoidHom.ker (affineFieldSourceHom A F Ω d.val) =
      arithmeticFirstMk π.toMonoidHom.ker (affineFieldSourceHom A F Ω e.val) :=
    (hq d.val).symm.trans (heq.trans (hq e.val))
  exact normalizationValues_eq_of_firstMk_eq (Γ := Gal(κ/k))
    k A κ Ω Q F Q' a π d e hd he heq'

end AnabelianGeometry.FiniteField.NativeKummer
